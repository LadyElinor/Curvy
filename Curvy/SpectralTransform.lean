module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Curvy.ArchimedeanFactor

/-! # Angular frequency, pole tests and residues of the completed log derivative -/

@[expose] public section

namespace Curvy.SpectralTransform

open Complex Filter MeasureTheory Topology
open scoped Real FourierTransform
noncomputable section

def angular (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, exp (I * z * t) * g t

theorem angular_fourier (g : ℝ → ℂ) (u : ℝ) :
    angular g u = 𝓕 g (-u / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, show -2 * π * t * (-u / (2 * π)) = u * t by
    field_simp]
  push_cast
  ring_nf

open scoped SchwartzMap

theorem angular_schwartz (g : 𝓢(ℝ, ℂ)) :
    ∃ h : 𝓢(ℝ, ℂ), ∀ u : ℝ, angular g u = h u := by
  let a : ℝˣ := Units.mk0 (-1 / (2 * π) : ℝ) (by exact div_ne_zero (by norm_num) (by positivity))
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ a) (𝓕 g), ?_⟩
  intro u
  rw [angular_fourier, ← SchwartzMap.fourier_coe]
  change _ = (𝓕 g) (u * (-1 / (2 * π)))
  congr 1
  ring

theorem angular_integrable (g : 𝓢(ℝ, ℂ)) (hg : ArchimedeanFactor.DensityGrowth) :
    Integrable (fun u : ℝ => angular g u * (ArchimedeanFactor.density u : ℂ)) := by
  obtain ⟨h, hh⟩ := angular_schwartz g
  simp_rw [hh]
  exact ArchimedeanFactor.integrable_density h hg

theorem angular_even {g : ℝ → ℂ} (hg : Function.Even g) : Function.Even (angular g) := by
  intro z
  unfold angular
  rw [← integral_neg_eq_self (fun t : ℝ => exp (I * -z * t) * g t) volume]
  simp [show ∀ t, g (-t) = g t from hg]

def zeroPole (g : ℝ → ℂ) := angular g (I / 2)
def onePole (g : ℝ → ℂ) := angular g (-I / 2)

theorem pole_moments (g : ℝ → ℂ) :
    zeroPole g = (∫ t : ℝ, exp (-(t : ℂ) / 2) * g t) ∧
    onePole g = (∫ t : ℝ, exp ((t : ℂ) / 2) * g t) := by
  unfold zeroPole onePole angular
  constructor <;> apply integral_congr_ae <;> filter_upwards with t
  · rw [← mul_div_assoc, I_mul_I]
    ring_nf
  · rw [← mul_div_assoc, mul_neg, I_mul_I]
    ring_nf

theorem pole_sum {g : ℝ → ℂ} (hg : Function.Even g) :
    zeroPole g + onePole g = 2 * angular g (I / 2) := by
  rw [zeroPole, onePole, neg_div, angular_even hg, two_mul]

/-- Twice the entire xi function, including its values at both poles. -/
def regular (s : ℂ) := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem regular_diff : Differentiable ℂ regular :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

theorem pole_split {s : ℂ} (hs : s ≠ 0) (ht : s ≠ 1) (hr : regular s ≠ 0) :
    logDeriv completedRiemannZeta s = logDeriv regular s - (1 / s + 1 / (s-1)) := by
  have eq : completedRiemannZeta =ᶠ[𝓝 s] fun z => regular z / (z * (z-1)) := by
    filter_upwards [eventually_ne_nhds hs, eventually_ne_nhds ht] with z hz hw
    rw [completedRiemannZeta_eq, regular, show 1-z = -(z-1) by ring]
    have := sub_ne_zero.mpr hw
    field_simp
    ring
  have hid := hasDerivAt_id' s
  have hsub := hid.sub_const 1
  have hne := sub_ne_zero.mpr ht
  rw [(logDeriv_congr_nhds eq).eq_of_nhds,
    logDeriv_fun_div (g := fun z => z * (z-1)) s hr (mul_ne_zero hs hne)
      (regular_diff s) (hid.mul hsub).differentiableAt,
    logDeriv_fun_mul (f := fun z => z) (g := fun z => z-1) s hs hne
      hid.differentiableAt hsub.differentiableAt,
    logDeriv_apply (fun z => z), logDeriv_apply (fun z => z-1), hid.deriv, hsub.deriv]

theorem completed_reflection {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have e : completedRiemannZeta ∘ (fun z : ℂ => 1 - z) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  have hf : DifferentiableAt ℂ completedRiemannZeta (1 - s) :=
    differentiableAt_completedZeta (sub_ne_zero.mpr h1.symm) (by simpa using h0)
  have h := congrArg (fun f : ℂ → ℂ => logDeriv f s) e
  change logDeriv (completedRiemannZeta ∘ (fun z : ℂ => 1 - z)) s = _ at h
  rw [logDeriv_comp (g := fun z : ℂ => 1 - z) hf hd.differentiableAt, hd.deriv] at h
  simpa using congrArg Neg.neg h

theorem log_residue_zero :
    Tendsto (fun z => z * logDeriv completedRiemannZeta z) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hr : regular 0 ≠ 0 := by simp [regular]
  have hc : ContinuousAt (logDeriv regular) 0 :=
    (regular_diff.analyticAt 0).deriv.continuousAt.div (regular_diff.continuous.continuousAt) hr
  have h : ContinuousAt (fun z => z * logDeriv regular z - 1 - z / (z-1)) 0 := by
    fun_prop (disch := norm_num)
  have ht := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  simp only [zero_mul, zero_sub, zero_div, sub_zero] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds (zero_ne_one : (0 : ℂ) ≠ 1)),
    eventually_nhdsWithin_of_eventually_nhds (regular_diff.continuous.continuousAt.eventually_ne hr)]
    with z hz h1 hreg
  change z ≠ 0 at hz
  rw [pole_split hz h1 hreg]
  have := sub_ne_zero.mpr h1
  field_simp
  ring

theorem log_residue_one :
    Tendsto (fun z => (z-1) * logDeriv completedRiemannZeta z) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hr : regular 1 ≠ 0 := by simp [regular]
  have hc : ContinuousAt (logDeriv regular) 1 :=
    (regular_diff.analyticAt 1).deriv.continuousAt.div regular_diff.continuous.continuousAt hr
  have h : ContinuousAt (fun z => (z-1) * logDeriv regular z - (z-1) / z - 1) 1 := by
    fun_prop (disch := norm_num)
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  simp only [sub_self, zero_mul, zero_div, zero_sub] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)),
    eventually_nhdsWithin_of_eventually_nhds
      (regular_diff.continuous.continuousAt.eventually_ne hr)]
    with z hz h0 hreg
  change z ≠ 1 at hz
  rw [pole_split h0 hz hreg]
  have := sub_ne_zero.mpr hz
  field_simp
  ring

end
end Curvy.SpectralTransform
