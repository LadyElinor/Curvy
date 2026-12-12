module

public import Curvy.ContourBoundary
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Moving the gamma integral to the critical line -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set SpectralTransform ArchimedeanFactor
open scoped ContDiff Real ComplexConjugate
noncomputable section

def gammaPart (g : ℝ → ℂ) (s : ℂ) := logDeriv Gammaℝ s * test g s
def gammaBound := ‖digamma 1‖ + ‖log (π : ℂ)‖ + 12

theorem gammaBound_pos : 0 < gammaBound := by unfold gammaBound; positivity

theorem gamma_diff {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ (logDeriv Gammaℝ) s := by
  have hn := Gammaℝ_ne_zero_of_re_pos h
  have hi : AnalyticAt ℂ (Gammaℝ⁻¹) s := differentiable_Gammaℝ_inv.analyticAt s
  have ha : AnalyticAt ℂ Gammaℝ s := by simpa only [inv_inv] using hi.inv (inv_ne_zero hn)
  exact ha.deriv.differentiableAt.div ha.differentiableAt hn

theorem gamma_estimate {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/2)) (y : ℝ) :
    ‖logDeriv Gammaℝ (line x y)‖ ≤ gammaBound + |y| := by
  have h := DigammaGrowth.digamma_bound (z := line x y / 2)
    (by simp; linarith [hx.1])
  have hb := norm_le_abs_re_add_abs_im (line x y)
  rw [line_re, line_im, abs_of_pos (show 0 < x by linarith [hx.1])] at hb
  rw [gamma_log_deriv (by rw [line_re]; linarith [hx.1]), norm_div, Complex.norm_ofNat]
  rw [norm_div, Complex.norm_ofNat] at h
  unfold gammaBound
  linarith [norm_sub_le (digamma (line x y / 2)) (log (π : ℂ)), hx.2, abs_nonneg y,
    norm_nonneg (digamma 1), norm_nonneg (log (π : ℂ))]

variable {g : ℝ → ℂ}

theorem gamma_integrable (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/2)) :
    Integrable (fun y => gammaPart g (line x y)) := by
  obtain ⟨f, hf⟩ := vertical_schwartz hg hc x
  have h₀ := (show Integrable (⇑f) from f.integrable).norm.const_mul gammaBound
  have h₁ := f.integrable_pow_mul (volume : Measure ℝ) 1
  have h : Continuous (fun y => logDeriv Gammaℝ (line x y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (gamma_diff (s := line x y) (by rw [line_re]; linarith [hx.1])).continuousAt.comp
        (show ContinuousAt (line x) y by unfold line; fun_prop)
  simp only [gammaPart, hf]
  apply (h₀.add h₁).mono' (h.mul f.continuous).aestronglyMeasurable
  filter_upwards with y
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_right (gamma_estimate hx y) (norm_nonneg _)).trans_eq
    (by simp [add_mul])

theorem gamma_shift (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    vertical (gammaPart g) (3/2) = vertical (gammaPart g) (1/2) := by
  have hab : uIcc (1/2 : ℝ) (3/2) = Icc (1/2) (3/2) := uIcc_of_le (by norm_num)
  have hlim := boundary_limit (L := logDeriv Gammaℝ) (a := 1/2) (b := 3/2)
    (C := gammaBound + 1) (k := 1) hg hc
    (gamma_integrable hg hc (by norm_num)) (gamma_integrable hg hc (by norm_num))
    (by rw [hab]; intro x hx; rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
    (by linarith [gammaBound_pos]) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with i hi
      intro y hy x hx
      rw [hab] at hx
      refine (gamma_estimate hx y).trans ?_
      rw [pow_one, hy]
      nlinarith [gammaBound_pos])
  have hz : ∀ R, boundary (gammaPart g) (1/2) (3/2) R = 0 := by
    apply boundary_zero
    intro z hz
    rw [hab] at hz
    exact (gamma_diff (by linarith [hz.1] : 0 < z.re)).mul (entire hg.continuous hc z)
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr
    (fun R => (hz R).symm))
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h)

theorem gamma_conj (s : ℂ) : logDeriv Gammaℝ (conj s) = conj (logDeriv Gammaℝ s) := by
  have he : conj ∘ Gammaℝ ∘ conj = Gammaℝ := by ext z; simp [Gammaℝ_conj]
  have h := congrFun (deriv_conj_conj (f := Gammaℝ)) (conj s)
  rw [he] at h
  simp only [Function.comp_apply, starRingEnd_self_apply] at h
  rw [logDeriv_apply, logDeriv_apply, h, Gammaℝ_conj, map_div₀]

theorem test_center (g : ℝ → ℂ) (u : ℝ) : test g (line (1/2) u) = angular g u := by
  rw [test, line, ofReal_div, ofReal_one, ofReal_ofNat, add_sub_cancel_left,
    mul_div_cancel_right₀ _ I_ne_zero]

theorem gamma_pair (he : Function.Even g) (u : ℝ) :
    gammaPart g (line (1/2) u) + gammaPart g (line (1/2) (-u)) =
      angular g u * (density u : ℂ) := by
  have h : line (1/2) (-u) = conj (line (1/2) u) := by simp [line, map_ofNat]
  have e : line (1/2) u = critical u := by simp [line, critical]
  rw [gammaPart, gammaPart, test_center, test_center, ofReal_neg, angular_even he, h,
    gamma_conj, ← add_mul, add_conj, e, density_eq, mul_comm]

theorem gamma_integral (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) :
    (π : ℂ)⁻¹ * vertical (gammaPart g) (3/2) = archTerm (fun u => angular g u) := by
  rw [gamma_shift hg hc, archTerm]
  have hi := gamma_integrable hg hc (x := 1/2) (by norm_num)
  simp_rw [← gamma_pair he]
  rw [integral_add hi hi.comp_neg,
    integral_neg_eq_self (fun u => gammaPart g (line (1/2) u)) volume]
  unfold vertical
  field_simp
  ring

end
end Curvy.Contour
