module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # Finite-field positive control: a single ordinary elliptic curve

The affine count and the algebraic trace recurrence are checked here.
The identification of the recurrence with point counts over extensions,
and the geometric trace formula, are separate external theorems.
-/

@[expose] public section

namespace Curvy.FiniteFieldCurve

/-- Affine pairs satisfying the short Weierstrass equation over F₅. -/
def affinePoints : Finset (ZMod 5 × ZMod 5) :=
  Finset.univ.filter fun xy => xy.2^2 = xy.1^3 + xy.1 + 1

theorem affine_count : affinePoints.card = 8 := by decide

theorem discriminant_nonzero : (-16 * (4 + 27) : ZMod 5) ≠ 0 := by decide

/-- Include the unique point at infinity of the chosen Weierstrass model.
The definition and geometric identification are explained in the note. -/
def baseCount : ℕ := affinePoints.card + 1

theorem base_count : baseCount = 9 := by
  rw [baseCount, affine_count]

theorem frobenius_trace : (5 : ℤ) + 1 - (baseCount : ℤ) = -3 := by
  rw [base_count]
  decide

/-- Algebraic identity for power sums of two roots with given sum and product. -/
theorem power_sum_recurrence {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    a^(n+2) + b^(n+2) =
      (a+b)*(a^(n+1)+b^(n+1)) - a*b*(a^n+b^n) := by
  simp only [pow_succ]
  ring

def traceRec : ℕ → ℤ
  | 0 => 2
  | 1 => -3
  | n+2 => -3 * traceRec (n+1) - 5 * traceRec n

/-- With the specified sum and product, the recursive sequence gives
the power sums for every index (not a geometric Frobenius theorem). -/
theorem traceRec_eq_power_sum {R : Type*} [CommRing R] (a b : R)
    (hs : a + b = -3) (hp : a * b = 5) (n : ℕ) :
    (traceRec n : R) = a^n + b^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [traceRec]
  | one => simpa [traceRec] using hs.symm
  | more n ih₀ ih₁ =>
    rw [traceRec, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      ih₁, ih₀, power_sum_recurrence, hs, hp]
    norm_num

def predictedCount (n : ℕ) : ℤ := 5^n + 1 - traceRec n

theorem predicted_counts :
    [predictedCount 1, predictedCount 2, predictedCount 3,
      predictedCount 4, predictedCount 5] = [9, 27, 108, 675, 3069] := by decide

/-- The numerator and denominator each have the same reciprocal symmetry. -/
def numerator (T : ℚ) : ℚ := 1 + 3*T + 5*T^2

def denominator (T : ℚ) : ℚ := (1-T)*(1-5*T)

theorem reciprocal_numerator (T : ℚ) (h : T ≠ 0) :
    5*T^2*numerator (1/(5*T)) = numerator T := by
  unfold numerator
  field_simp
  ring

theorem reciprocal_denominator (T : ℚ) (h : T ≠ 0) :
    5*T^2*denominator (1/(5*T)) = denominator T := by
  unfold denominator
  field_simp
  ring

theorem no_pole_cancellation :
    numerator 1 = 9 ∧ numerator (1/5) = 9/5 ∧
      denominator 1 = 0 ∧ denominator (1/5) = 0 := by
  norm_num [numerator, denominator]

end Curvy.FiniteFieldCurve
