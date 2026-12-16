module

public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-! # Primitives for pairs of height differences

A height is infinite at the matching residue characteristic. Two different
prime heights can never both be infinite. Truncated minima give a primitive
even where neither untruncated height is a globally defined rational function.
-/

@[expose] public section

namespace Curvy.HeightBoundary

/-- An absent natural number denotes infinite height. -/
abbrev Height := Option ℕ

def next (a : Height) : Height := a.map Nat.succ

/-- The last case is outside the arithmetic domain of a pair of distinct primes. -/
def shorter : Height → Height → ℕ
  | some a, some b => min a b
  | some a, none => a
  | none, some b => b
  | none, none => 0

def left (a b : Height) : ℚ := shorter a (next b)
def right (a b : Height) : ℚ := shorter a b

/-- Exactly one of the two increments is one. The offset resolves tied heights. -/
theorem split_unit (a b : Height) (h : a ≠ none ∨ b ≠ none) :
    (left (next a) b - left a b) + (right a (next b) - right a b) = 1 := by
  cases a <;> cases b <;> simp [left, right, shorter, next] at *

variable {X I : Type*}

/-- The first differential in the Koszul cochains of the power maps. -/
def dOne (D : I → X → X) (z : I → X → ℚ) (p q : I) (x : X) : ℚ :=
  (z q (D p x) - z q x) - (z p (D q x) - z p x)

/-- Components of a one-cochain supported on two generators. -/
def pairPrimitive [DecidableEq I] (p q : I) (a b : X → Height) (u : X → ℚ)
    (r : I) (x : X) : ℚ :=
  if r = q then left (a x) (b x) * u x
  else if r = p then -(right (a x) (b x) * u x) else 0

theorem pair_boundary [DecidableEq I] (D : I → X → X) (p q : I) (hpq : p ≠ q)
    (a b : X → Height) (u : X → ℚ) (x : X)
    (h : a x ≠ none ∨ b x ≠ none)
    (hp : a (D p x) = next (a x) ∧ b (D p x) = b x ∧ u (D p x) = u x)
    (hq : a (D q x) = a x ∧ b (D q x) = next (b x) ∧ u (D q x) = u x) :
    dOne D (pairPrimitive p q a b u) p q x = u x := by
  simp only [dOne, pairPrimitive, hpq, ite_true, ite_false, hp.1, hp.2.1, hp.2.2,
    hq.1, hq.2.1, hq.2.2]
  calc
    _ = ((left (next (a x)) (b x) - left (a x) (b x)) +
        (right (a x) (next (b x)) - right (a x) (b x))) * u x := by ring
    _ = u x := by rw [split_unit _ _ h, one_mul]

/-- No unwanted boundary component in any other prime direction. -/
theorem other_boundary [DecidableEq I] (D : I → X → X) (p q r s : I)
    (hrp : r ≠ p) (hrq : r ≠ q) (a b : X → Height) (u : X → ℚ) (x : X)
    (hr : a (D r x) = a x ∧ b (D r x) = b x ∧ u (D r x) = u x) :
    dOne D (pairPrimitive p q a b u) r s x = 0 := by
  simp [dOne, pairPrimitive, hrp, hrq, hr.1, hr.2.1, hr.2.2]

/-- A finite height already makes the sector a boundary for its one generator. -/
theorem height_boundary (D : X → X) (h : X → ℕ) (u : X → ℚ) (x : X)
    (hh : h (D x) = h x + 1) (hu : u (D x) = u x) :
    (h (D x) : ℚ) * u (D x) - h x * u x = u x := by
  rw [hh, hu, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]

end Curvy.HeightBoundary
