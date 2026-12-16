module

public import Curvy.TameFive
public import Curvy.IndependentPhaseCounts
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # What the degree-two symbol can read from two dyadic digits

Test a specific assignment of digits to rational exponents. A phase
digit is an observable in the existing tower model. No identification
of the cohomology of the cyclotomic field with K₂(ℚ) is assumed.
-/

@[expose] public section
namespace Curvy.Steinberg
open IndependentPhaseCounts ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem symbol_powers (a b : ℕ) : sym (3^a) (5^b) = (a*b) • sym 3 5 := by
  have h : sym 3 (5^b) = b • sym 3 5 := by
    induction b with
    | zero =>
      have e := right (x := 3) (y := 1) (z := 1) (by norm_num) one_ne_zero one_ne_zero
      simpa using e.symm
    | succ b ih =>
      rw [pow_succ, right (by norm_num) (by positivity) (by norm_num), ih, succ_nsmul]
  induction a with
  | zero =>
    have e := left (x := 1) (y := 1) (z := 5^b) one_ne_zero one_ne_zero (by positivity)
    simpa using e.symm
  | succ a ih =>
    rw [pow_succ, left (by positivity) (by norm_num) (by positivity), ih, h, Nat.succ_mul,
      add_smul]

def readDigits (n : ℕ) (a b : ZMod (2^n)) : K₂ := (a.val*b.val) • sym 3 5

private theorem reduce_four (k : ℕ) : k • sym 3 5 = (k%4) • sym 3 5 := by
  conv_lhs => rw [← Nat.mod_add_div k 4, add_smul, Nat.mul_comm 4, mul_smul, four_kills,
    smul_zero, add_zero]

/-- The rule using arbitrary representatives descends precisely from depth two. -/
theorem read_iff (n : ℕ) :
    (∀ a b : ℕ, readDigits n a b = sym (3^a) (5^b)) ↔ 2 ≤ n := by
  constructor
  · intro h
    have e := h (2^n) 1
    rw [ZMod.natCast_self, readDigits, ZMod.val_zero, zero_mul, zero_smul, symbol_powers,
      mul_one] at e
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e.symm
    rw [exact_order] at hd
    by_contra! hn
    interval_cases n <;> norm_num at hd
  · intro hn a b
    have hd : 4 ∣ 2^n := Nat.pow_dvd_pow 2 hn
    have h : (a % 2^n * (b % 2^n)) % 4 = a*b % 4 :=
      ((Nat.mod_modEq a _).of_dvd hd).mul ((Nat.mod_modEq b _).of_dvd hd)
    rw [readDigits, ZMod.val_natCast, ZMod.val_natCast, symbol_powers,
      reduce_four, h, ← reduce_four]

/-- The two input digits remain recoverable after any forward return,
even though the simultaneous scaling annihilates the symbol. -/
theorem return_loss (n m : ℕ) (hm : 0 < m) :
    Function.Injective (returnPhases 2 2 n m) ∧
    ∀ x : Phase 2 2 n, readDigits (n+m) (returnPhases 2 2 n m x 0)
      (returnPhases 2 2 n m x 1) = 0 := by
  refine ⟨returnPhases_injective _ _ _, fun x => ?_⟩
  simp only [readDigits, returnPhases, KummerClasses.returnDigit_val]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, exact_order]
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 (show 1 ≤ m from hm)
  rw [hk]
  exact ⟨k*k*(x 0).val*(x 1).val, by ring⟩

/-- A rational additive readout of this class cannot supply the squarefree
Euler coefficient at 15. -/
theorem moebius_obstruction (f : K₂ →+ ℚ) :
    (μ 15 : ℤ) = 1 ∧ f (sym 3 5) ≠ (μ 15 : ℚ) := by
  have h : μ 15 = 1 := by
    rw [show 15 = 3*5 by decide,
      isMultiplicative_moebius.map_mul_of_coprime (by decide),
      moebius_apply_prime (by decide), moebius_apply_prime (by decide)]
    norm_num
  exact ⟨h, by rw [rational_vanishes, h]; norm_num⟩

end
end Curvy.Steinberg
