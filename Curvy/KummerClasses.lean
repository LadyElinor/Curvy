module

public import Curvy.DyadicCylinder

/-! # Residue classes of translations of a phase digit

This module concerns an additive digit in ℤₚ when all translations by b*c, c ∈ ℤₚ,
are allowed. A separate arithmetic argument is required to realize those
translations by automorphisms of a given root tower.
-/

@[expose] public section

namespace Curvy.KummerClasses

variable {p : ℕ} [Fact p.Prime]

/-- Additive subgroup of shifts by the multiples of b. -/
noncomputable def translations (b : ℤ_[p]) : AddSubgroup ℤ_[p] :=
  (Ideal.span {b}).toAddSubgroup

theorem translations_eq_kernel (n : ℕ) (u : ℤ_[p]ˣ) :
    translations ((p : ℤ_[p]) ^ n * (u : ℤ_[p])) = (PadicInt.toZModPow n).toAddMonoidHom.ker := by
  unfold translations
  rw [Ideal.span_singleton_mul_right_unit u.isUnit, ← PadicInt.ker_toZModPow]
  rfl

/-- Digits are in the same translation orbit exactly when their residues agree.
The level n = 0 is included and has a single class. -/
theorem translate_iff_same_residue (n : ℕ) (u : ℤ_[p]ˣ) (x y : ℤ_[p]) :
    (∃ c : ℤ_[p], y = x + ((p : ℤ_[p]) ^ n * (u : ℤ_[p])) * c) ↔
      PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  let b : ℤ_[p] := (p : ℤ_[p]) ^ n * (u : ℤ_[p])
  calc
    (∃ c : ℤ_[p], y = x + b * c) ↔ y - x ∈ translations b := by
      change _ ↔ y - x ∈ Ideal.span {b}
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c, add_sub_cancel_left x _⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, by simpa [add_comm] using sub_eq_iff_eq_add.mp hc⟩
    _ ↔ _ := by
      rw [translations_eq_kernel n u]
      change (PadicInt.toZModPow n) (y - x) = 0 ↔ _
      rw [map_sub, sub_eq_zero]
      exact eq_comm

/-- The orbit count is the additive subgroup index, independent of the unit. -/
theorem translation_index (n : ℕ) (u : ℤ_[p]ˣ) :
    (translations ((p : ℤ_[p]) ^ n * (u : ℤ_[p]))).index = p ^ n := by
  rw [translations_eq_kernel, DyadicCylinder.reduction_kernel_index]

/-- Multiplication by pᵐ between the two residue levels of a phase digit. -/
def returnDigit (p n m : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n + m)) :=
  ((p ^ m * x.val : ℕ) : ZMod (p ^ (n + m)))

/-- Multiplication on representatives does not wrap at the finer level. -/
theorem returnDigit_val (n m : ℕ) (x : ZMod (p ^ n)) :
    (returnDigit p n m x).val = p ^ m * x.val := by
  apply ZMod.val_natCast_of_lt
  rw [pow_add, Nat.mul_comm (p ^ n)]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (pow_pos (Fact.out : p.Prime).pos m)

/-- The finite return is induced by multiplication on the p-adic integers. -/
theorem returnDigit_reduction (n m : ℕ) (x : ℤ_[p]) :
    returnDigit p n m (PadicInt.toZModPow n x) =
      PadicInt.toZModPow (n + m) ((p : ℤ_[p]) ^ m * x) := by
  let r := (PadicInt.toZModPow n x).val
  have hres : PadicInt.toZModPow n (r : ℤ_[p]) = PadicInt.toZModPow n x := by
    simp [r]
  obtain ⟨c, hc⟩ := (translate_iff_same_residue n 1 (r : ℤ_[p]) x).mpr hres
  calc
    returnDigit p n m (PadicInt.toZModPow n x) =
        PadicInt.toZModPow (n + m) ((p : ℤ_[p]) ^ m * (r : ℤ_[p])) := by
      change ((p ^ m * r : ℕ) : ZMod (p ^ (n + m))) = _
      simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast]
    _ = PadicInt.toZModPow (n + m) ((p : ℤ_[p]) ^ m * x) := by
      apply (translate_iff_same_residue (n + m) 1 _ _).mp
      refine ⟨c, ?_⟩
      rw [hc, mul_add, pow_add]
      simp [mul_assoc, mul_comm]

theorem returnDigit_injective (n m : ℕ) : Function.Injective (returnDigit p n m) := by
  intro x y h
  apply ZMod.val_injective
  have hval := congrArg ZMod.val h
  rw [returnDigit_val, returnDigit_val] at hval
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos m) hval

/-- The image contains pⁿ of the pⁿ⁺ᵐ finer classes. -/
theorem returnDigit_image_card (n m : ℕ) :
    (Finset.univ.image (returnDigit p n m)).card = p ^ n := by
  rw [Finset.card_image_of_injective _ (returnDigit_injective n m), Finset.card_univ, ZMod.card]

theorem returnDigit_image_fraction (n m : ℕ) :
    ((Finset.univ.image (returnDigit p n m)).card : ℚ) /
      Fintype.card (ZMod (p ^ (n + m))) = 1 / (p : ℚ) ^ m := by
  rw [returnDigit_image_card, ZMod.card, Nat.cast_pow, Nat.cast_pow, pow_add]
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

end Curvy.KummerClasses
