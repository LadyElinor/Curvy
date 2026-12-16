module

public import Curvy.ReturnGrowth

/-! # A growth test for continuing an analytic germ

The derivatives below are only taken at zero. In particular the
definition requires no values of a continued function away from zero. -/

@[expose] public section
namespace Curvy.Disk
open Complex Filter Metric SpectralSupport Topology
open scoped NNReal ENNReal
noncomputable section

/-- Ordinary Taylor coefficients at zero. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

variable {f g : ℂ → ℂ} {r C : ℝ}

theorem coeff_congr (h : f =ᶠ[𝓝 0] g) : coeff f = coeff g := by
  funext n
  rw [coeff, coeff, h.iteratedDeriv_eq n]

theorem coeff_cauchy (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hC : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖coeff f n‖ ≤ C / r ^ n := by
  have hn := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.differentiableOn.diffContOnCl_ball (c := 0) (R := r) Set.Subset.rfl) hC
  rw [coeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact hn.trans_eq (by ring)

theorem coeff_bound (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    ∃ C : ℝ, ∀ n, ‖coeff f n‖ ≤ C * r⁻¹ ^ n := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.differentiableOn.continuousOn.mono sphere_subset_closedBall)
  refine ⟨C, fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact coeff_cauchy hr hf hC n

theorem rate_of_analytic_disk {q : ℝ} (hq : 0 < q)
    (hf : AnalyticOnNhd ℂ f (ball 0 q⁻¹)) : RateAtMost (coeff f) q := by
  intro R hR
  obtain ⟨b, hb, hbR⟩ := exists_between hR
  have hb0 := hq.trans hb
  have hr : b⁻¹ < q⁻¹ := (inv_lt_inv₀ hb0 hq).mpr hb
  obtain ⟨C, hC⟩ := coeff_bound (inv_pos.mpr hb0) (hf.mono (closedBall_subset_ball hr))
  simpa only [inv_inv] using
    (rate_of_bound (u := coeff f) (C := C) (inv_pos.mpr (inv_pos.mpr hb0))
      (Eventually.of_forall hC) R (by simpa only [inv_inv] using hbR))

theorem le_radius_of_rate {q : ℝ} {a : ℕ → ℂ} (hq : 0 < q) (h : RateAtMost a q)
    (b : ℝ≥0) (hb : (b : ℝ) = q⁻¹) :
    (b : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro t ht
  by_cases h0 : t = 0
  · simp [h0]
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast pos_of_ne_zero h0
  have ht1 : (t : ℝ) < q⁻¹ := by
    rw [← hb]
    exact (ENNReal.coe_lt_coe.mp ht : t < b)
  apply (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_eventually_le (r := t) 1
  filter_upwards [h (t : ℝ)⁻¹ ((lt_inv_comm₀ hq ht0).mpr ht1)] with n hn
  rw [FormalMultilinearSeries.ofScalars_norm]
  exact (mul_le_mul_of_nonneg_right hn (pow_pos ht0 n).le).trans_eq
    (by rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow])

/-- The series constructs an extension of the germ. The input function
may have arbitrary values outside the initial neighborhood. -/
theorem rate_iff_extension {q : ℝ} (hq : 0 < q) (hf : AnalyticAt ℂ f 0) :
    RateAtMost (coeff f) q ↔
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 q⁻¹) ∧ g =ᶠ[𝓝 0] f := by
  constructor
  · intro h
    let P := FormalMultilinearSeries.ofScalars ℂ (coeff f)
    let t : ℝ≥0 := ⟨q⁻¹, (inv_pos.mpr hq).le⟩
    have ht : 0 < (t : ℝ≥0∞) := ENNReal.coe_pos.mpr (inv_pos.mpr hq : 0 < q⁻¹)
    have hrad : (t : ℝ≥0∞) ≤ P.radius := le_radius_of_rate hq h t rfl
    have hd := (P.hasFPowerSeriesOnBall (ht.trans_le hrad)).mono ht hrad
    have ha := hd.analyticOnNhd
    rw [eball_coe] at ha
    refine ⟨P.sum, ha, ?_⟩
    have hh : HasFPowerSeriesAt f P 0 := hf.hasFPowerSeriesAt
    filter_upwards [hh.eventually_hasSum, hd.hasFPowerSeriesAt.eventually_hasSum] with z hz hs
    simpa only [zero_add] using hs.unique hz
  · rintro ⟨g,hg,he⟩
    rw [← coeff_congr he]
    exact rate_of_analytic_disk hq hg

end
end Curvy.Disk
