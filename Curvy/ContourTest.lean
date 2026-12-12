module

public import Curvy.StripDecay

/-! # Entire tests on vertical lines and angular Fourier inversion -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory SpectralTransform
open scoped ContDiff Real FourierTransform SchwartzMap
noncomputable section

def line (a u : ℝ) : ℂ := a + u * I
def test (g : ℝ → ℂ) (s : ℂ) := angular g ((s - 1/2) / I)

variable {g : ℝ → ℂ}

theorem test_eq (g : ℝ → ℂ) (s : ℂ) :
    test g s = ∫ t : ℝ, exp ((s - 1/2) * t) * g t := by
  unfold test angular
  simp only [mul_div_cancel₀ _ I_ne_zero]

theorem entire (hg : Continuous g) (hc : HasCompactSupport g) :
    Differentiable ℂ (test g) := by
  intro s
  let F := fun z : ℂ => fun t : ℝ => exp ((z - 1/2) * t) * g t
  let D := fun z : ℂ => fun t : ℝ => exp ((z - 1/2) * t) * t * g t
  let B := fun t : ℝ => Real.exp ((‖s - 1/2‖ + 1) * |t|) * |t| * ‖g t‖
  have cf (z : ℂ) : Continuous (F z) := by unfold F; fun_prop
  have ci : Integrable (F s) := (cf s).integrable_of_hasCompactSupport hc.mul_left
  have cb : Integrable B := (show Continuous B by unfold B; fun_prop).integrable_of_hasCompactSupport
    hc.norm.mul_left
  have cd : Continuous (D s) := by unfold D; fun_prop
  rw [show test g = fun z => ∫ t, F z t from funext (test_eq g)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one) (Eventually.of_forall fun z =>
      (cf z).aestronglyMeasurable) ci (F' := D) cd.aestronglyMeasurable ?_ cb ?_).2.differentiableAt
  · filter_upwards with t
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    unfold D B
    rw [norm_mul, norm_mul, norm_exp, norm_real, Real.norm_eq_abs]
    gcongr
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le_norm_sub_add_norm_sub z s (1/2)])
      (abs_nonneg _)
  · filter_upwards with t
    intro z _
    simpa only [F, D, one_mul] using ((((hasDerivAt_id' z).sub_const (1/2)).mul_const
      (t : ℂ)).cexp.mul_const (g t))

def tilt (a : ℝ) (g : ℝ → ℂ) (t : ℝ) := exp (((a : ℂ) - 1/2) * t) * g t

theorem tilt_schwartz (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ⇑f = tilt a g := by
  have hs : HasCompactSupport (tilt a g) := hc.mul_left
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  exact ⟨hs.toSchwartzMap (by unfold tilt; fun_prop), rfl⟩

theorem test_line (g : ℝ → ℂ) (a u : ℝ) :
    test g (line a u) = angular (tilt a g) u := by
  rw [test_eq, angular]
  apply integral_congr_ae
  filter_upwards with t
  rw [tilt, ← mul_assoc, ← exp_add]
  unfold line
  ring_nf

theorem vertical_schwartz (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u : ℝ, test g (line a u) = f u := by
  obtain ⟨f, hf⟩ := tilt_schwartz hg hc a
  obtain ⟨h, hh⟩ := angular_schwartz f
  exact ⟨h, fun u => by rw [test_line, ← hf, hh]⟩

theorem inversion (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a t : ℝ) :
    (∫ u : ℝ, exp (-((u : ℂ) * I) * t) * test g (line a u)) =
      2 * (π : ℂ) * tilt a g t := by
  obtain ⟨f, hf⟩ := tilt_schwartz hg hc a
  let F := fun v : ℝ => exp ((↑(-2 * π * v * -t) : ℂ) * I) • 𝓕 (⇑f) v
  have hi : (∫ v, F v) = f t := by
    rw [← Real.fourier_real_eq_integral_exp_smul, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have he (u : ℝ) : exp (-((u : ℂ) * I) * t) * test g (line a u) = F ((-1/(2*π)) * u) := by
    rw [test_line, ← hf, angular_fourier]
    unfold F
    rw [smul_eq_mul, show -2 * π * (-1 / (2*π) * u) * -t = -u * t by field_simp]
    push_cast
    ring_nf
  simp_rw [he]
  rw [Measure.integral_comp_mul_left, hi, hf, real_smul]
  simp [abs_div, abs_mul, abs_of_pos Real.pi_pos]

end
end Curvy.Contour
