module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.PSeries

/-! # Time translation on one primitive orbit

On the circle of length L the translation eigenfrequencies, in cycles per
unit time, are k/L. Poisson summation on a Schwartz time test yields the
two-sided lattice of all integer returns with mass L. Retaining both time
cohomology degrees on finite label spaces gives two conjugate operators.
-/

@[expose] public section

namespace Curvy.TimeCircleTrace

open MeasureTheory
open scoped FourierTransform SchwartzMap Real

private theorem fourier_rescale (f : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (w : ℝ) :
    𝓕 (fun t => f (t * L)) w = (L⁻¹ : ℝ) • 𝓕 f (w / L) := by
  simp only [Real.fourier_real_eq]
  let g := fun y : ℝ => 𝐞 (-(y * (w / L))) • f y
  have he (t : ℝ) : g (t * L) = 𝐞 (-(t * w)) • f (t * L) := by
    simp [g, mul_assoc, mul_div_cancel₀ _ hL.ne']
  calc
    _ = ∫ t : ℝ, g (t * L) := by simp_rw [he]
    _ = _ := by rw [Measure.integral_comp_mul_right, abs_of_pos (inv_pos.mpr hL)]

/-- Absolute convergence of the spectral or geometric sampling on any
positive lattice follows from the decay of the rescaled Schwartz function. -/
theorem summable_samples (φ : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => ‖φ (k * a)‖) := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have hs : Summable (fun k : ℤ => ψ k) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((ψ.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  exact hs.norm

/-- The Fourier convention is exp(-2πitξ). Both orientations and zero time
are included. Excluding zero time amounts to taking a test vanishing there. -/
theorem poisson_period (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) :
    (∑' k : ℤ, 𝓕 φ (k / L)) = (L : ℂ) * ∑' m : ℤ, φ (m * L) := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L hL.ne')
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have val (t : ℝ) : ψ t = φ (t * L) := rfl
  have sc (w : ℝ) : 𝓕 ψ w = (L : ℂ)⁻¹ * 𝓕 φ (w / L) := by
    have hh := fourier_rescale (φ : ℝ → ℂ) hL w
    change ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w =
      (L : ℂ)⁻¹ * ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (w / L)
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      show (ψ : ℝ → ℂ) = fun t => φ (t * L) from funext val]
    simpa only [Complex.real_smul, Complex.ofReal_inv] using hh
  have h := ψ.tsum_eq_tsum_fourier 0
  simp only [zero_add, val, AddCircle.coe_zero, fourier_eval_zero, mul_one, sc, tsum_mul_left] at h
  rw [h, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hL.ne')]

/-- A time test isolating an arbitrary signed repetition receives its
primitive length, including for the four repetitions ±1 and ±2. -/
theorem isolated_return (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) (j : ℤ)
    (h : ∀ m : ℤ, m ≠ j → φ (m * L) = 0) :
    (∑' k : ℤ, 𝓕 φ (k / L)) = (L : ℂ) * φ (j * L) := by
  rw [poisson_period φ hL, tsum_eq_single j h]

/-- If the time degree-one space identifies with degree zero by the
invariant time form and transport intertwines, their alternating trace
vanishes for any finite-dimensional coefficient transfer. -/
theorem time_supertrace {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (e : V ≃ₗ[ℚ] W) (T : Module.End ℚ V) (U : Module.End ℚ W)
    (transport : ∀ x, U (e x) = e (T x)) :
    LinearMap.trace ℚ V T - LinearMap.trace ℚ W U = 0 := by
  have h : e.conj T = U := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa using (transport y).symm
  rw [← h, LinearMap.trace_conj', sub_self]

end Curvy.TimeCircleTrace
