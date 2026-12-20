module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite algebraic controls inspired by the December 2026 BSD and tensor
geometry manuscripts. These theorems do not use BSD or a spectral hypothesis. -/

namespace Curvy.ArithmeticTensorControls

/-- Power sums, rather than coefficients of the reciprocal Euler factor. -/
def powerTrace {R : Type*} [CommRing R] (a p : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n + 2 => a * powerTrace a p (n + 1) - p * powerTrace a p n

/-- The polynomial recurrence computes the sum of powers of two roots. -/
theorem powerTrace_roots {R : Type*} [CommRing R] (x y : R) :
    ∀ n : ℕ, powerTrace (x + y) (x * y) n = x ^ n + y ^ n
  | 0 => by simp [powerTrace]; ring
  | 1 => by simp [powerTrace]
  | n + 2 => by
    rw [powerTrace, powerTrace_roots x y (n + 1), powerTrace_roots x y n]
    simp only [pow_succ]
    ring

theorem trace_square {R : Type*} [CommRing R] (a p : R) :
    powerTrace a p 2 = a^2 - 2*p := by
  simp [powerTrace]; ring

/-- Distinct logarithmic rank integrals may attain their maxima on disjoint cuts.
After exponentiation in base two, the disjoint-block sum has value (d+1)^2;
the proposed maximum-plus-width bound is 4d. -/
theorem cut_integral_not_softmax (d : ℝ) (hd : 1 < d) :
    4*d < (d+1)^2 := by
  have h : 0 < (d-1)*(d-1) := mul_pos (sub_pos.mpr hd) (sub_pos.mpr hd)
  nlinarith

/-- Two-variable AM–GM in multiplicative form, a local matrix control. -/
theorem two_weight_AMGM (x y : ℝ) : 4*x*y ≤ (x+y)^2 := by
  nlinarith [sq_nonneg (x-y)]

end Curvy.ArithmeticTensorControls
