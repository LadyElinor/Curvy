module

public import Curvy.ThetaTrace
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A low-height exclusion from the positive theta kernel

At a strip zero, the entire part of the completed zeta function
has prescribed size. Compare this with the real endpoint at two.
-/

@[expose] public section
namespace Curvy.Geometry
open Complex
open scoped Real
noncomputable section

theorem completed_at_two :
    completedRiemannZeta₀ 2 = ((π / 6 - 1 / 2 : ℝ) : ℂ) := by
  have he : completedRiemannZeta₀ 2 =
      riemannZeta 2 * Gammaℝ 2 + 1/2 + 1/(1-2) := by
    rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by norm_num)),
      completedRiemannZeta_eq]
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [he, riemannZeta_two, Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num,
    cpow_neg_one, div_self (by norm_num : (2 : ℂ) ≠ 0), Gamma_one]
  push_cast
  field_simp
  ring

theorem strip_endpoint (p : Point) :
    ‖completedRiemannZeta₀ p.val‖ < 59/2500 := by
  obtain ⟨_,hl,hu⟩ := (point_iff _).mp p.property
  apply (ZetaGrowth.strip_sharp (R := 2) (by linarith : 1-2 ≤ p.val.re)
    (by linarith)).trans_lt
  rw [Complex.ofReal_ofNat, completed_at_two, norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d4]

theorem strip_product (p : Point) :
    ‖p.val‖ * ‖p.val - 1‖ * ‖completedRiemannZeta₀ p.val‖ = 1 := by
  have hz := (spectrum _).mp p.property
  rw [symbol_eq, SpectralTransform.regular, add_eq_zero_iff_eq_neg] at hz
  simpa only [norm_mul, norm_neg, norm_one] using congrArg norm hz

/-- No numerical zero list or zero-location conjecture is used. -/
theorem height_sq_gt (p : Point) : 293/7 < p.val.im^2 := by
  obtain ⟨_,hl,hu⟩ := (point_iff _).mp p.property
  have hsq : ‖p.val‖^2 + ‖p.val-1‖^2 ≤ 2 * p.val.im^2 + 1 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    nlinarith
  have hb : ‖p.val‖ * ‖p.val-1‖ ≤ p.val.im^2 + 1/2 := by
    nlinarith [sq_nonneg (‖p.val‖ - ‖p.val-1‖)]
  have he := mul_le_mul hb (strip_endpoint p).le (norm_nonneg _) (by positivity)
  rw [strip_product p] at he
  linarith

end
end Curvy.Geometry
