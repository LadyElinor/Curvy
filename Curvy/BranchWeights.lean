module

public import Curvy.OddDescent
public import Curvy.LocalDilation

/-! # Signed weights for the selected common coefficient

Use the actual restriction of the reversible dyadic return to the kernel of
the cubing difference. The multiplication by the local-field factor is a
product-model calculation. No ambient trace identity is assumed.
-/

@[expose] public section

namespace Curvy.BranchSupport

/-- Restrict the dyadic automorphism to degree zero of the odd-return complex. -/
noncomputable def commonAction : CommonLine ≃ₗ[ℚ] CommonLine :=
  (action ℕ).ofSubmodules CommonLine CommonLine (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (common_fixed ⟨y, hy⟩).1.symm ▸ hy
    · intro hx
      exact ⟨x, hx, (common_fixed ⟨x, hx⟩).1⟩)

/-- The degree-one quotient vanishes by odd_difference_surjective.
The only remaining relative trace is this one, for every signed power. -/
theorem common_trace (z : ℤ) :
    LinearMap.trace ℚ _ ((commonAction ^ z).toLinearMap) = 1 := by
  have h : commonAction = 1 := by
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (common_fixed x).1
  have : Module.Finite ℚ CommonLine := Module.Finite.equiv commonEquiv
  have hpow : (commonAction ^ z).toLinearMap = LinearMap.id := by rw [h, one_zpow]; rfl
  rw [hpow, LinearMap.trace_id, ← commonEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

open LocalDilation

/-- Use the primitive length in both directions, with centering supplied
by the completed-field displacement factor. -/
noncomputable def weighted (z : ℤ) (u : ℚ_[2]) : ℝ :=
  (LinearMap.trace ℚ _ ((commonAction ^ z).toLinearMap) : ℚ) * Real.log 2 * centeredFactor u

theorem signed_weights (m : ℕ) (hm : 0 < m) :
    let u := (2 : ℚ_[2]) ^ m
    weighted m u = Real.log 2 / Real.sqrt (2^m) ∧
    weighted (-(m : ℤ)) u⁻¹ = Real.log 2 / Real.sqrt (2^m) ∧
    -(weighted m u + weighted (-(m : ℤ)) u⁻¹) = centeredPrimeWeight (2 ^ m) := by
  dsimp only
  obtain ⟨hf, hb⟩ := prime_power_returns (p := 2) m hm
  norm_num only [Nat.cast_ofNat] at hf hb
  rw [prime_weight_eq_dilation (p := 2) m hm]
  norm_num only [weighted, common_trace, Rat.cast_one, one_mul, hf.2, hb.2, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring⟩

end Curvy.BranchSupport
