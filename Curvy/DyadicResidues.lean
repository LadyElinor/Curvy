module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! # Positive doubling returns on dyadic residue classes

The trace of pullback at a finite level counts the fixed residues of the
endomorphism. Modulo two, pullback sends the difference
of the two residue indicators to the common mode.
-/

@[expose] public section

namespace Curvy.DyadicResidues

/-- At every level, the only fixed residue of a positive return is zero. -/
theorem fixed_iff_zero (N m : ℕ) (hm : 0 < m) (x : ZMod (2 ^ N)) :
    2 ^ m * x = x ↔ x = 0 := by
  constructor
  · intro hx
    have hiter (r : ℕ) : ((2 : ZMod (2 ^ N)) ^ m) ^ r * x = x := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, mul_assoc, hx, ih]
    have hN := hiter N
    have hzero : (2 : ZMod (2 ^ N)) ^ N = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ N)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [← pow_mul, Nat.succ_mul, pow_add, hzero, mul_zero, zero_mul] at hN
    exact hN.symm
  · rintro rfl
    exact mul_zero _

/-- The diagonal count of the pullback on all residue indicators. -/
theorem fixed_count (N m : ℕ) (hm : 0 < m) :
    (Finset.univ.filter (fun x : ZMod (2 ^ N) => 2 ^ m * x = x)).card = 1 := by
  have hset : Finset.univ.filter (fun x : ZMod (2 ^ N) => 2 ^ m * x = x) = {0} := by
    ext x
    simp [fixed_iff_zero N m hm]
  simp [hset]

/-- Matrix of pullback by the m-th return on residue indicators modulo 2ᴺ. -/
def returnMatrix (N m : ℕ) : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℝ :=
  fun x y => if 2 ^ m * x = y then 1 else 0

theorem returnMatrix_apply (N m : ℕ) (f : ZMod (2 ^ N) → ℝ) (x : ZMod (2 ^ N)) :
    (returnMatrix N m).mulVec f x = f (2 ^ m * x) := by
  simp [returnMatrix, Matrix.mulVec, dotProduct, ite_mul]

theorem returnMatrix_trace (N m : ℕ) (hm : 0 < m) : (returnMatrix N m).trace = 1 := by
  simp [Matrix.trace, Matrix.diag, returnMatrix, fixed_iff_zero N m hm]

/-- Pullback under doubling on the two residue classes. -/
def pullback (f : ZMod 2 → ℝ) (x : ZMod 2) : ℝ := f (2 * x)

def common : ZMod 2 → ℝ := fun _ => 1

def difference (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

/-- The differential of the two-term complex on residue functions. -/
def differential (f : ZMod 2 → ℝ) : ℝ := f 0 - f 1

theorem pullback_apply (f : ZMod 2 → ℝ) (x : ZMod 2) : pullback f x = f 0 := by
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simp [pullback, h]

/-- The first return fixes the common mode and sends the difference mode to it. -/
theorem pullback_modes : pullback common = common ∧ pullback difference = common := by
  constructor <;> funext x <;> simp [pullback_apply, difference, common]

/-- The second return has the same action on every function as the first. -/
theorem pullback_idempotent (f : ZMod 2 → ℝ) : pullback (pullback f) = pullback f := by
  funext x
  simp [pullback_apply]

/-- The induced degree-one return is zero, so pullback commutes with the differential. -/
theorem differential_pullback (f : ZMod 2 → ℝ) : differential (pullback f) = 0 := by
  simp [differential, pullback_apply]

theorem differential_eq_zero_iff (f : ZMod 2 → ℝ) :
    differential f = 0 ↔ ∃ c : ℝ, f = fun _ => c := by
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    have heq := sub_eq_zero.mp h
    funext x
    fin_cases x
    · rfl
    · exact heq.symm
  · rintro ⟨c, rfl⟩
    simp [differential]

theorem differential_surjective : Function.Surjective differential := by
  intro c
  refine ⟨fun x => if x = 0 then c else 0, ?_⟩
  simp [differential]

end Curvy.DyadicResidues
