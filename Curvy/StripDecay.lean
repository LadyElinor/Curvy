module

public import Curvy.SpectralTransform

/-! # Decay of the angular transform throughout a strip -/

@[expose] public section
namespace Curvy.StripDecay

open Complex MeasureTheory SpectralTransform
open scoped ContDiff
noncomputable section

variable {g : ℝ → ℂ}

theorem angular_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    angular (deriv g) z = -(I * z * angular g z) := by
  let u := fun t : ℝ => exp (I * z * t)
  let d := fun t : ℝ => I * z * u t
  have hu : ∀ t : ℝ, HasDerivAt u (d t) t := by
    intro t
    have h := ((hasDerivAt_id' t).ofReal_comp.const_mul (I * z)).cexp
    simpa [u, d, mul_comm] using h
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have cd : Continuous d := continuous_const.mul cu
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := g)
    (u' := d) (v' := deriv g) (fun t _ => hu t)
    (fun t _ => ((contDiff_infty_iff_deriv.mp hg).1 t).hasDerivAt)
    (cu.mul (contDiff_infty_iff_deriv.mp hg).2.continuous |>.integrable_of_hasCompactSupport
      hc.deriv.mul_left)
    ((cd.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((cu.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
  rw [show angular (deriv g) z = ∫ t, u t * deriv g t from rfl, h]
  simp only [d, mul_assoc, integral_const_mul]
  rfl

def majorant (g : ℝ → ℂ) (t : ℝ) := Real.exp |t| * ‖g t‖

theorem angular_bound (hg : Continuous g) (hc : HasCompactSupport g)
    {z : ℂ} (hz : |z.im| ≤ 1) : ‖angular g z‖ ≤ ∫ t, majorant g t := by
  have h : Integrable (majorant g) :=
    ((continuous_abs.rexp).mul hg.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  apply norm_integral_le_of_norm_le h
  filter_upwards with t
  rw [norm_mul, norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul,
    one_mul, zero_sub]
  exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) hz)

def constant (g : ℝ → ℂ) (k : ℕ) := ∫ t, majorant (iteratedDeriv k g) t

theorem constant_nonneg (g : ℝ → ℂ) (k : ℕ) : 0 ≤ constant g k :=
  integral_nonneg (fun t => by unfold majorant; positivity)

/-- The bound is uniform even at nonreal spectral arguments. -/
theorem strip_decay (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ)
    (z : ℂ) (hz : |z.im| ≤ 1) : ‖z‖ ^ k * ‖angular g z‖ ≤ constant g k := by
  induction k generalizing g with
  | zero => simpa [constant] using angular_bound hg.continuous hc hz
  | succ k ih =>
    have h := ih (contDiff_infty_iff_deriv.mp hg).2 hc.deriv
    rw [angular_deriv hg hc, norm_neg, norm_mul, norm_mul, norm_I, one_mul,
      ← mul_assoc, ← pow_succ] at h
    simpa only [constant, iteratedDeriv_succ'] using h

end
end Curvy.StripDecay
