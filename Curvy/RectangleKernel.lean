module

public import Curvy.ContourBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The Cauchy kernel on a positively oriented rectangle -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set
open scoped Real
noncomputable section

def kernel (p z : ℂ) := (z-p)⁻¹

private theorem log_edge {a b : ℝ} (z d : ℂ)
    (h : ∀ x ∈ uIcc a b, z + x * d ∈ slitPlane) :
    d * (∫ x : ℝ in a..b, (z + x * d)⁻¹) = log (z + b*d) - log (z + a*d) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hd := (((hasDerivAt_id' (x : ℂ)).mul_const d).const_add z).clog (h x hx)
    simpa only [one_mul, div_eq_mul_inv] using hd.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((show Continuous (fun x : ℝ => z + x * d) by
      fun_prop).continuousOn.inv₀ fun x hx => slitPlane_ne_zero (h x hx))

theorem kernel_across {p : ℂ} {y : ℝ} (hy : y ≠ p.im) (a b : ℝ) :
    across (kernel p) a b y = log (line b y - p) - log (line a y - p) := by
  have h := log_edge (a := a) (b := b) (y*I-p) 1 (by
    intro x _
    apply mem_slitPlane_iff.mpr
    right
    simpa using sub_ne_zero.mpr hy)
  simp only [one_mul, mul_one] at h
  have he (x : ℝ) : line x y - p = y*I-p+x := by unfold line; ring
  simp only [across, kernel, he]
  exact h

theorem kernel_right {p : ℂ} {b : ℝ} (hb : p.re < b) (R : ℝ) :
    I * segment (kernel p) b R = log (line b R - p) - log (line b (-R) - p) := by
  have h := log_edge (a := -R) (b := R) (b-p) I (by
    intro x _
    exact mem_slitPlane_iff.mpr (Or.inl (by simp [hb])))
  have he (x : ℝ) : line b x - p = b-p+x*I := by unfold line; ring
  simp only [segment, kernel, he]
  exact h

theorem kernel_left {p : ℂ} {a : ℝ} (ha : a < p.re) (R : ℝ) :
    I * segment (kernel p) a R = log (-(line a R - p)) - log (-(line a (-R) - p)) := by
  have h := log_edge (a := -R) (b := R) (p-a) (-I) (by
    intro x _
    exact mem_slitPlane_iff.mpr (Or.inl (by simp [ha])))
  have he (x : ℝ) : p-a+x*(-I) = -(line a x - p) := by unfold line; ring
  simp only [he, inv_neg, intervalIntegral.integral_neg, neg_mul_neg] at h
  exact h

theorem kernel_boundary {p : ℂ} {a b R : ℝ} (ha : a < p.re) (hb : p.re < b)
    (hr : |p.im| < R) : boundary (kernel p) a b R = 2 * π * I := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hr
  have hm : (line a (-R) - p).im < 0 := by simp [hl]
  have hp : 0 < (line a R - p).im := by simp [hu]
  rw [boundary, kernel_across hl.ne, kernel_across hu.ne', kernel_right hb, kernel_left ha]
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp,
    arg_neg_eq_arg_add_pi_of_im_neg hm, ofReal_sub, ofReal_add]
  ring

end
end Curvy.Contour
