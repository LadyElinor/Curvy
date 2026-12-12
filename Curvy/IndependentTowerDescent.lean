module

public import Curvy.IndependentPhaseCounts
public import Curvy.RootTowerOrbitTrace

/-! # Signed finite traces after descent of independent digits

The quotient map in this module is any surjection intertwining the positive
return. Orbit classes carry the measure pushed from the uniform digit cover.
The reverse normalization is derived from the sizes of the coarse and fine
phase grids. This is a theorem about the specified finite observation model,
not an identification of the coefficient complex on the arithmetic space.
-/

@[expose] public section

namespace Curvy.IndependentTowerDescent

open Function Matrix IndependentPhaseCounts RootTowerOrbitTrace

/-- Positive return on `r` dyadic coordinates at one fixed depth. -/
def step (r n m : ℕ) (x : Phase 2 r n) : Phase 2 r n :=
  fun i => 2 ^ m * x i

/-- The iterate is multiplication by the corresponding power in every coordinate. -/
theorem step_iterate (r n m k : ℕ) (x : Phase 2 r n) :
    (step r n m)^[k] x = fun i => ((2 : ZMod (2 ^ n)) ^ m) ^ k * x i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    funext i
    simp [step, pow_succ, mul_assoc]

/-- Every digit vector collapses to the origin after at most `n` positive returns. -/
theorem step_collapse (r n m : ℕ) (hm : 0 < m) (x : Phase 2 r n) :
    (step r n m)^[n] x = 0 := by
  have hzero : (2 : ZMod (2 ^ n)) ^ n = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [step_iterate]
  funext i
  change ((2 : ZMod (2 ^ n)) ^ (k + 1)) ^ n * x i = 0
  rw [← pow_mul, Nat.succ_mul, pow_add, hzero, mul_zero, zero_mul]

/-- The coarse-to-fine cardinal ratio is the product Haar image fraction. -/
theorem grid_ratio (r n m : ℕ) :
    (Fintype.card (Phase 2 r n) : ℝ) / Fintype.card (Phase 2 r (n + m)) =
      ((2 : ℝ) ^ m)⁻¹ ^ r := by
  rw [phase_card, phase_card, Nat.cast_pow, Nat.cast_pow]
  simp only [Nat.cast_ofNat, Nat.add_mul, pow_add, pow_mul]
  field_simp
  rw [← mul_pow]
  simp

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Exact signed traces on every equivariant finite quotient, with the pushed
orbit weights. The reverse normalization comes from the digit grids. -/
theorem quotient_signed_traces (r n m : ℕ) (hm : 0 < m)
    (π : Phase 2 r n → Y) (g : Y → Y)
    (onto : Surjective π) (comm : Semiconj π (step r n m) g) :
    let c := (Fintype.card (Phase 2 r n) : ℝ) / Fintype.card (Phase 2 r (n + m))
    (quotientPullback g).trace = 1 ∧
      (descendedReverse π (step r n m) c).trace = ((2 : ℝ) ^ m)⁻¹ ^ r := by
  dsimp only
  obtain ⟨hf, hb⟩ := descended_traces (step r n m) g π onto comm 0
    (by funext i; simp [step]) n (step_collapse r n m hm)
    ((Fintype.card (Phase 2 r n) : ℝ) / Fintype.card (Phase 2 r (n + m)))
  exact ⟨hf, hb.trans (grid_ratio r n m)⟩

/-- Removing the common cyclotomic digit leaves the r radical-coordinate
inverse factor. Both factors must use the same product-Haar normalization. -/
theorem remove_cyclotomic_factor (r m : ℕ) :
    (((2 : ℝ) ^ m)⁻¹ ^ (r + 1)) / ((2 : ℝ) ^ m)⁻¹ =
      ((2 : ℝ) ^ m)⁻¹ ^ r := by
  rw [pow_succ]
  exact mul_div_cancel_right₀ _ (inv_ne_zero (pow_ne_zero _ (by norm_num)))

end Curvy.IndependentTowerDescent
