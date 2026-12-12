module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Curvy

/-- The logarithmic step of lcm(1,...,n) is the von Mangoldt function. -/
theorem log_lcmUpto_ratio (n : ℕ) :
    Real.log ((Nat.lcmUpto (n + 1) : ℝ) / (Nat.lcmUpto n : ℝ)) =
      ArithmeticFunction.vonMangoldt (n + 1) := by
  rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)),
    ← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  ring

/-- The coefficient at log n in the prime side of the even, centered explicit formula. -/
noncomputable def centeredPrimeWeight (n : ℕ) : ℝ :=
  -2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- Arithmetic target for the m-fold traversal of a prime orbit. The
primitive period remains in the numerator at every positive repetition. -/
theorem centeredPrimeWeight_prime_pow (p : Nat.Primes) {m : ℕ} (hm : 0 < m) :
    centeredPrimeWeight (p.val ^ m) =
      -2 * Real.log (p.val : ℝ) / Real.sqrt ((p.val : ℝ) ^ m) := by
  rw [centeredPrimeWeight, ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
    ArithmeticFunction.vonMangoldt_apply_prime p.property, Nat.cast_pow]

/-- Primitive prime-orbit coefficient for an even centered test. -/
theorem centeredPrimeWeight_prime (p : Nat.Primes) :
    centeredPrimeWeight p.val = -2 * Real.log (p.val : ℝ) / Real.sqrt (p.val : ℝ) := by
  simpa only [pow_one] using centeredPrimeWeight_prime_pow p Nat.one_pos

/-- First repetition: the time is 2 log p and the denominator is p. -/
theorem centeredPrimeWeight_prime_sq (p : Nat.Primes) :
    centeredPrimeWeight (p.val ^ 2) = -2 * Real.log (p.val : ℝ) / (p.val : ℝ) := by
  rw [centeredPrimeWeight_prime_pow p (by decide : 0 < 2),
    Real.sqrt_sq (Nat.cast_nonneg p.val)]

/-- The primitive period at 2 contributes −√2 log 2. -/
theorem centeredPrimeWeight_two : centeredPrimeWeight 2 = -Real.sqrt 2 * Real.log 2 := by
  rw [centeredPrimeWeight, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply (div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne').2
  calc
    -2 * Real.log 2 = -(Real.sqrt 2 * Real.sqrt 2) * Real.log 2 := by rw [hs]
    _ = -Real.sqrt 2 * Real.log 2 * Real.sqrt 2 := by ring

/-- At 4 the period log 2 repeats twice and contributes −log 2. -/
theorem centeredPrimeWeight_four : centeredPrimeWeight 4 = -Real.log 2 := by
  have h := (log_lcmUpto_ratio 3).symm
  have h₃ : Nat.lcmUpto 3 = 6 := by decide
  have h₄ : Nat.lcmUpto 4 = 12 := by decide
  norm_num [h₃, h₄] at h
  have hs : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [centeredPrimeWeight, h, hs]
  ring

/-- At 6, whose prime divisors are distinct, the prime contribution vanishes. -/
theorem centeredPrimeWeight_six : centeredPrimeWeight 6 = 0 := by
  have h := (log_lcmUpto_ratio 5).symm
  have h₅ : Nat.lcmUpto 5 = 60 := by decide
  have h₆ : Nat.lcmUpto 6 = 60 := by decide
  norm_num [h₅, h₆] at h
  simp [centeredPrimeWeight, h]

end Curvy
