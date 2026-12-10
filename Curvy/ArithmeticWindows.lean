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
