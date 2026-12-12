module

public import Curvy.ResidualCompletion
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Residue classes in scaled intervals on the time coordinate

Numerators in a fixed odd residue modulus meet every positive open
interval after division by every sufficiently large dyadic power.
-/

@[expose] public section

namespace Curvy.CongruenceTime

open Filter

/-- At each sufficiently large dyadic denominator one can simultaneously
prescribe an odd numerator's finite exponent class and its scaled time. -/
theorem odd_residue_in_interval {d : ℕ} (hd : Odd d) (r : ZMod d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ Odd n ∧ (n : ZMod d) = r ∧
      a < (n : ℝ) / 2^k ∧ (n : ℝ) / 2^k < b := by
  obtain ⟨v, hv, ho, hr⟩ := ResidualCompletion.odd_representative hd r
  obtain ⟨e, he⟩ := hd
  have hD : (0 : ℝ) < 2 * d := by
    have : 0 < d := by omega
    positivity
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hpow.eventually_gt_atTop (((v : ℝ) + 2*d) / (b-a))] with k hk
  have hw := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
  have h2 : 0 < (2 : ℝ)^k := by positivity
  let t := ⌊(a*2^k)/(2*d : ℝ)⌋₊
  have hlo : a*(2 : ℝ)^k < ((t : ℝ) + 1) * (2*d) :=
    (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  have hhi : (t : ℝ) * (2*d) ≤ a*2^k :=
    (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (mul_nonneg ha h2.le) hD.le))
  refine ⟨v + 2*(d*(t+1)), by omega, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw'⟩ := ho
    exact ⟨w + d*(t+1), by omega⟩
  · simp [Nat.cast_add, Nat.cast_mul, hr]
  · apply (lt_div_iff₀ h2).mpr
    push_cast
    nlinarith [show (0 : ℝ) ≤ v by positivity]
  · apply (div_lt_iff₀ h2).mpr
    push_cast
    nlinarith

/-- The threshold can be chosen uniformly over all exponent classes.
This also allows a target class that depends on the dyadic denominator. -/
theorem uniform_residue_in_interval {d : ℕ} (hd : Odd d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ZMod d, ∃ n : ℕ, 0 < n ∧ Odd n ∧ (n : ZMod d) = r ∧
      a < (n : ℝ) / 2^k ∧ (n : ℝ) / 2^k < b := by
  have : NeZero d := ⟨by obtain ⟨e, h⟩ := hd; omega⟩
  exact eventually_all.mpr (fun r => odd_residue_in_interval hd r ha hab)

end Curvy.CongruenceTime
