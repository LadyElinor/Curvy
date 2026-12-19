module

public import Curvy.SpectralTests
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrate nonzero-valuation shells against the stated local normalization

The pointwise factors are already proved in LocalDilation. Here a measure
on the local field (restriction/pushforward of multiplicative Haar away
from zero) has the stated mass on both shells. No unit-shell
regularization or global trace theorem is asserted.
-/

@[expose] public section

namespace Curvy.AdelicShellAlignment

open MeasureTheory
open scoped ENNReal
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]
variable [MeasurableSpace (ℚ_[p])] [BorelSpace (ℚ_[p])]

def shell (r : ℝ) : Set ℚ_[p] := {u | ‖u‖ = r}

theorem measurable_shell (r : ℝ) : MeasurableSet (shell (p := p) r) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet

/-- Time in the local term h(u⁻¹) is log |u⁻¹| = -log |u|.
The unit shell and zero are not part of the evaluation below. -/
def rawTest (g : ℝ → ℝ) (u : ℚ_[p]) : ℝ :=
  g (-Real.log ‖u‖) / ‖1 - u‖

def signedTest (g : ℝ → ℝ) (u : ℚ_[p]) : ℝ :=
  -LocalDilation.centeredFactor u * g (-Real.log ‖u‖)

omit [MeasurableSpace (ℚ_[p])] [BorelSpace (ℚ_[p])] in
/-- Verify the sign and half-density convention independently of any trace. -/
theorem signed_eq_twist (g : ℝ → ℝ) {u : ℚ_[p]} (hu : u ≠ 0) :
    signedTest g u =
      -Real.exp (Real.log ‖u‖ / 2) * rawTest g u := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : Real.exp (Real.log ‖u‖ / 2) = Real.sqrt ‖u‖ := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hnorm.le (Real.exp_pos _).le).mpr
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hnorm]
  rw [hs]
  unfold signedTest rawTest LocalDilation.centeredFactor
  ring

/-- If the mass of a shell is finite and equals log p, a constant on
that shell integrates to this mass times the constant. -/
theorem integral_on_shell (μ : Measure ℚ_[p]) (r : ℝ) (f : ℚ_[p] → ℝ)
    (c : ℝ) (hmass : μ (shell r) = ENNReal.ofReal (Real.log (p : ℝ)))
    (hf : ∀ u ∈ shell r, f u = c) :
    (∫ u in shell r, f u ∂μ) = Real.log (p : ℝ) * c := by
  rw [setIntegral_congr_fun (measurable_shell r) hf, setIntegral_const,
    measureReal_def, hmass, ENNReal.toReal_ofReal]
  · rfl
  · exact Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)

/-- Integrate the uncentered local test on both nonunit shells. -/
theorem raw_shell_pair (μ : Measure ℚ_[p]) (g : ℝ → ℝ)
    (m : ℕ) (hm : 0 < m)
    (hsmall : μ (shell (((p : ℝ)^m)⁻¹)) = ENNReal.ofReal (Real.log (p : ℝ)))
    (hlarge : μ (shell ((p : ℝ)^m)) = ENNReal.ofReal (Real.log (p : ℝ))) :
    (∫ u in shell (((p : ℝ)^m)⁻¹), rawTest g u ∂μ) =
      Real.log (p : ℝ) * g (Real.log ((p : ℝ)^m)) ∧
    (∫ u in shell ((p : ℝ)^m), rawTest g u ∂μ) =
      Real.log (p : ℝ) * (g (-Real.log ((p : ℝ)^m)) / (p : ℝ)^m) := by
  constructor
  · apply integral_on_shell μ _ _ _ hsmall
    intro u hu
    change ‖u‖ = ((p : ℝ)^m)⁻¹ at hu
    have h := (LocalDilation.shell_factors m hm u).1 hu
    unfold rawTest
    rw [hu, Real.log_inv, neg_neg, div_eq_mul_inv, h.1, mul_one]
  · apply integral_on_shell μ _ _ _ hlarge
    intro u hu
    change ‖u‖ = (p : ℝ)^m at hu
    have h := (LocalDilation.shell_factors m hm u).2 hu
    unfold rawTest
    rw [hu, div_eq_mul_inv, h.1, ← div_eq_mul_inv]

/-- Integrate the negative centered local test; each orientation has
the same prefactor, with its own signed test argument. -/
theorem signed_shell_pair (μ : Measure ℚ_[p]) (g : ℝ → ℝ)
    (m : ℕ) (hm : 0 < m)
    (hsmall : μ (shell (((p : ℝ)^m)⁻¹)) = ENNReal.ofReal (Real.log (p : ℝ)))
    (hlarge : μ (shell ((p : ℝ)^m)) = ENNReal.ofReal (Real.log (p : ℝ))) :
    (∫ u in shell (((p : ℝ)^m)⁻¹), signedTest g u ∂μ) =
      -(Real.log (p : ℝ) / Real.sqrt ((p : ℝ)^m)) * g (Real.log ((p : ℝ)^m)) ∧
    (∫ u in shell ((p : ℝ)^m), signedTest g u ∂μ) =
      -(Real.log (p : ℝ) / Real.sqrt ((p : ℝ)^m)) * g (-Real.log ((p : ℝ)^m)) := by
  constructor
  · rw [integral_on_shell μ _ _ (-(1 / Real.sqrt ((p : ℝ)^m)) *
      g (Real.log ((p : ℝ)^m))) hsmall]
    · ring
    · intro u hu
      change ‖u‖ = ((p : ℝ)^m)⁻¹ at hu
      have h := (LocalDilation.shell_factors m hm u).1 hu
      unfold signedTest
      rw [h.2, hu, Real.log_inv, neg_neg]
  · rw [integral_on_shell μ _ _ (-(1 / Real.sqrt ((p : ℝ)^m)) *
      g (-Real.log ((p : ℝ)^m))) hlarge]
    · ring
    · intro u hu
      change ‖u‖ = (p : ℝ)^m at hu
      have h := (LocalDilation.shell_factors m hm u).2 hu
      unfold signedTest
      rw [h.2, hu]

/-- The two shell integrals agree with the existing packet term, before
any summation over places or limit to a global distribution. -/
theorem packet_integral (μ : Measure ℚ_[p]) (g : ℝ → ℝ) (k : ℕ)
    (hsmall : μ (shell (((p : ℝ)^(k+1))⁻¹)) = ENNReal.ofReal (Real.log (p : ℝ)))
    (hlarge : μ (shell ((p : ℝ)^(k+1))) = ENNReal.ofReal (Real.log (p : ℝ))) :
    (∫ u in shell (((p : ℝ)^(k+1))⁻¹), signedTest g u ∂μ) +
    (∫ u in shell ((p : ℝ)^(k+1)), signedTest g u ∂μ) =
      SpectralTests.packetTerm g (⟨p,hp.out⟩, k) := by
  obtain ⟨h₁,h₂⟩ := signed_shell_pair μ g (k+1) (by omega) hsmall hlarge
  rw [h₁,h₂]
  unfold SpectralTests.packetTerm
  rw [Real.log_pow]
  ring

end

end Curvy.AdelicShellAlignment
