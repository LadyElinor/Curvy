module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Curvy.DigammaGrowth
public import Curvy.PacketPrimeTrace
public import Curvy.TimeCircleTrace

/-! # The logarithmic derivative of the archimedean factor -/

@[expose] public section

namespace Curvy.ArchimedeanFactor

open Complex Filter Topology
open scoped Real
noncomputable section

theorem gamma_log_deriv {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (digamma (s / 2) - log (π : ℂ)) / 2 := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh : 0 < (s / 2).re := by simp [hs]
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hh
    simp at hh
    exact (Nat.cast_nonneg m).not_gt hh
  have hd := (hasDerivAt_id' s).div_const (2 : ℂ)
  have hn := (hasDerivAt_neg' s).div_const (2 : ℂ)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ)^z) (-s / 2) :=
    (hasDerivAt_id' (-s / 2)).differentiableAt.const_cpow (Or.inl hp)
  rw [show Gammaℝ = fun z : ℂ => (π : ℂ)^(-z / 2) * Gamma (z / 2) from rfl,
    logDeriv_fun_mul (f := fun z : ℂ => (π : ℂ)^(-z / 2)) (g := fun z : ℂ => Gamma (z/2)) s (cpow_ne_zero_iff.mpr (Or.inl hp))
      (Gamma_ne_zero_of_re_pos hh) (hn.differentiableAt.const_cpow (Or.inl hp))
      ((differentiableAt_Gamma _ hm).comp s hd.differentiableAt),
    hd.logDeriv_Gamma hm]
  rw [show (fun z : ℂ => (π : ℂ)^(-z / 2)) =
    (fun w : ℂ => (π : ℂ)^w) ∘ (fun z : ℂ => -z / 2) from rfl,
    logDeriv_comp (g := fun z : ℂ => -z/2) hpow hn.differentiableAt, logDeriv_const_cpow hp, hn.deriv]
  ring

/-- A local equality suffices because Mathlib assigns total values at poles. -/
theorem completed_split {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta s =
      (digamma (s / 2) - log (π : ℂ)) / 2 + logDeriv riemannZeta s := by
  have hg := Gammaℝ_ne_zero_of_re_pos hs
  have hd : DifferentiableAt ℂ Gammaℝ s := by
    have hi : DifferentiableAt ℂ (Gammaℝ⁻¹) s := differentiable_Gammaℝ_inv.differentiableAt
    simpa only [inv_inv] using hi.inv (inv_ne_zero hg)
  have h : completedRiemannZeta =ᶠ[𝓝 s] fun z => Gammaℝ z * riemannZeta z := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hs)] with z hzr
    have hr : 0 < z.re := hzr
    have h0 : z ≠ 0 := fun h => by simp [h] at hr
    rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hr)]
  rw [(logDeriv_congr_nhds h).eq_of_nhds, logDeriv_fun_mul s hg hz hd
    (differentiableAt_riemannZeta h1), gamma_log_deriv hs]

def critical (u : ℝ) : ℂ := 1 / 2 + u * I

def density (u : ℝ) : ℝ := (digamma (1 / 4 + (u : ℂ) * I / 2)).re - Real.log π

theorem density_eq (u : ℝ) :
    density u = 2 * (logDeriv Gammaℝ (critical u)).re := by
  have hp : 0 < (critical u).re := by norm_num [critical]
  rw [gamma_log_deriv hp, show critical u / 2 = 1 / 4 + (u : ℂ) * I / 2 by unfold critical; ring]
  simp [density, log_ofReal_re]
  ring

/-- On the half-plane of convergence the prime and gamma parts combine
to give the logarithmic derivative of the actual completed function. -/
theorem packets_completed {s : ℂ} (hs : 1 < s.re) :
    HasSum (PacketPrimeTrace.laplaceTerm s)
      ((digamma (s / 2) - log (π : ℂ)) / 2 - logDeriv completedRiemannZeta s) := by
  have h1 : s ≠ 1 := fun e => by simp [e] at hs
  rw [completed_split (zero_lt_one.trans hs) h1 (riemannZeta_ne_zero_of_one_lt_re hs),
    sub_add_cancel_left, logDeriv_apply, ← neg_div]
  exact PacketPrimeTrace.hasSum_forward hs

open MeasureTheory
open scoped SchwartzMap

theorem continuous_density : Continuous density := by
  have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    change 0 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_Gamma
    intro m e
    rw [e] at hz
    simp at hz
    exact (Nat.cast_nonneg m).not_gt hz
  apply continuous_iff_continuousAt.mpr
  intro u
  let f := fun v : ℝ => 1 / 4 + (v : ℂ) * I / 2
  have hp : 0 < (f u).re := by norm_num [f]
  have ha := hd.analyticAt (z := f u)
    (continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
  have hc : ContinuousAt digamma (f u) :=
    ha.deriv.continuousAt.div ha.continuousAt (Gamma_ne_zero_of_re_pos hp)
  exact (continuous_re.continuousAt.comp (hc.comp (show ContinuousAt f u by
    unfold f; fun_prop))).sub continuousAt_const

def archTerm (h : ℝ → ℂ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ u : ℝ, h u * (density u : ℂ)

theorem archTerm_eq (h : ℝ → ℂ) :
    archTerm h = (π : ℂ)⁻¹ * ∫ u : ℝ, h u * ((logDeriv Gammaℝ (critical u)).re : ℂ) := by
  unfold archTerm
  simp_rw [density_eq, ofReal_mul, ofReal_ofNat, mul_left_comm (h _) (2 : ℂ)]
  rw [integral_const_mul]
  field_simp

def DensityGrowth : Prop := ∃ C : ℝ, ∀ u : ℝ, ‖density u‖ ≤ C * (1 + ‖u‖)

theorem density_growth : DensityGrowth := by
  refine ⟨‖digamma 1‖ + ‖Real.log π‖ + 10, fun u => ?_⟩
  let z := (1 / 4 + (u : ℂ) * I / 2 : ℂ)
  have hz : ‖z‖ ≤ 1 / 4 + ‖u‖ / 2 := by
    unfold z
    refine (norm_add_le _ _).trans ?_
    simp
  have hd := DigammaGrowth.digamma_bound (z := z) (by norm_num [z])
  unfold density
  refine (norm_sub_le _ _).trans ?_
  have hr : ‖(digamma z).re‖ ≤ ‖digamma z‖ := abs_re_le_norm _
  change ‖(digamma z).re‖ + _ ≤ _
  nlinarith [norm_nonneg u, norm_nonneg (digamma 1), norm_nonneg (Real.log π)]

theorem integrable_density (h : 𝓢(ℝ, ℂ)) :
    Integrable (fun u : ℝ => h u * (density u : ℂ)) := by
  obtain ⟨C, hC⟩ := density_growth
  have h₀ := h.integrable_pow_mul (volume : Measure ℝ) 0
  have h₁ := h.integrable_pow_mul (volume : Measure ℝ) 1
  apply ((h₀.add h₁).const_mul C).mono'
    (h.continuous.mul (continuous_ofReal.comp continuous_density)).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, norm_real]
  calc
    _ ≤ ‖h x‖ * (C * (1 + ‖x‖)) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    _ = _ := by simp only [Pi.add_apply]; ring

end
end Curvy.ArchimedeanFactor
