module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.NormNum

/-! # Haar probabilities of prime-power congruence cylinders

The normalized additive measure on the p-adic integers assigns mass p⁻ᵐ
to multiples of pᵐ. These statements evaluate candidate transverse tubes.
Identifying such a measure with the local trace of an arithmetic dynamical
system requires separate geometric input.
-/

@[expose] public section

open MeasureTheory
open TopologicalSpace
open scoped ENNReal

namespace Curvy.DyadicCylinder
variable {p : ℕ} [Fact p.Prime]

/-- Reduction modulo pᵐ gives the index of the congruence subgroup. -/
theorem reduction_kernel_index (m : ℕ) :
    (((PadicInt.toZModPow (p := p) m).toAddMonoidHom).ker).index = p ^ m := by
  rw [← AddMonoidHom.comap_bot, AddSubgroup.index_comap_of_surjective ⊥
    (ZMod.ringHom_surjective _), AddSubgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card]

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

/-- A congruence ball for the completed p-adic integers has its Haar probability mass. -/
theorem measure_pow_dvd (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (m : ℕ) :
    μ {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} = 1 / (p : ℝ≥0∞) ^ m := by
  let f := PadicInt.toZModPow (p := p) m
  let H := f.toAddMonoidHom.ker
  have hset : (H : Set ℤ_[p]) = {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} := by
    ext x
    change x ∈ RingHom.ker f ↔ _
    rw [show RingHom.ker f = _ from PadicInt.ker_toZModPow m, Ideal.mem_span_singleton]
    rfl
  have hmeas : MeasurableSet (H : Set ℤ_[p]) := by
    rw [hset]
    have eq : {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} = {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := by
      ext x
      exact (Ideal.mem_span_singleton.symm.trans (PadicInt.norm_le_pow_iff_mem_span_pow x m).symm)
    rw [eq]
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  have idx : H.index = p ^ m := reduction_kernel_index m
  have hs : (p : ℝ≥0∞) ^ m * μ H = 1 := by
    simpa [idx] using H.index_mul_measure hmeas μ
  rw [← hset]
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  apply (ENNReal.eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)) (by finiteness)).2
  exact hs

/-- Relative tube mass is independent of the base level, with exact equality. -/
theorem normalized_tube_mass (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (N m : ℕ) :
    (p : ℝ≥0∞) ^ N * μ {x : ℤ_[p] | (p : ℤ_[p]) ^ (N + m) ∣ x} =
      1 / (p : ℝ≥0∞) ^ m := by
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  apply (ENNReal.eq_div_iff (pow_ne_zero _ hp) (by finiteness)).2
  rw [← mul_assoc, ← pow_add, Nat.add_comm m N, measure_pow_dvd, one_div,
    ENNReal.mul_inv_cancel (pow_ne_zero _ hp) (by finiteness)]

/-- Exact normalized mass of a displacement tube when its p-adic multiplier has norm pᵐ. -/
theorem displacement_tube_mass (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (N m : ℕ) (u : ℚ_[p])
    (hu : ‖1 - u‖ = (p : ℝ) ^ m) :
    (p : ℝ≥0∞) ^ N * μ {x : ℤ_[p] | ‖(1 - u) * (x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ))} =
      1 / (p : ℝ≥0∞) ^ m := by
  rw [← normalized_tube_mass μ N m]
  congr 2
  ext x
  change ‖(1 - u) * (x : ℚ_[p])‖ ≤ _ ↔ (p : ℤ_[p]) ^ (N + m) ∣ x
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    norm_mul, hu, PadicInt.norm_coe]
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [mul_comm, ← le_div_iff₀ (pow_pos hp m)]
  simp only [zpow_neg, zpow_natCast, pow_add, div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Concrete Haar measure normalized by the compact group ℤₚ itself. -/
noncomputable def normalizedHaar (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts ℤ_[p])

instance : IsProbabilityMeasure (normalizedHaar p) where
  measure_univ := by
    simpa [normalizedHaar] using
      (Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts ℤ_[p])))

instance : Measure.IsAddHaarMeasure (normalizedHaar p) := by
  unfold normalizedHaar
  infer_instance

noncomputable section

local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The first two dyadic cylinders have mass one half and one quarter. -/
theorem first_two :
    normalizedHaar 2 {x : ℤ_[2] | 2 ∣ x} = 1 / 2 ∧
    normalizedHaar 2 {x : ℤ_[2] | 4 ∣ x} = 1 / 4 := by
  constructor
  · simpa using measure_pow_dvd (normalizedHaar 2) 1
  · convert measure_pow_dvd (normalizedHaar 2) 2 using 1 <;> norm_num

end

end Curvy.DyadicCylinder
