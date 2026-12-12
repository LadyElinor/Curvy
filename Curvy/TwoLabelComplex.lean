module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A two-term complex for identifying the two labels over 2

Write the two vertex values as (s+t,s-t). Their difference is 2t, so the
differential has row (0,2) in the common/difference basis. The degree-one
line changes sign under exchange of the labels. This models descent to a
single value. The ambient normal action is a separate input.
-/

@[expose] public section

namespace Curvy.TwoLabel

def differential : Matrix (Fin 1) (Fin 2) ℝ := !![0, 2]

theorem differential_on_modes (s t : ℝ) :
    differential.mulVec ![s, t] 0 = 2 * t := by
  simp [differential, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Degree-zero return in the common/difference basis. -/
def evenReturn (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]

/-- Return on the degree-one sign line. -/
def oddReturn (b : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![b]

theorem return_commutes_iff (a b c : ℝ) :
    differential * evenReturn a b = oddReturn c * differential ↔ b = c := by
  constructor
  · intro h
    have e := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M 0 1) h
    simpa [evenReturn, oddReturn, Matrix.mul_diagonal, Matrix.diagonal_mul,
      differential, mul_comm c] using e
  · rintro rfl
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [evenReturn, oddReturn, Matrix.mul_diagonal, Matrix.diagonal_mul,
        differential, mul_comm]

/-- The alternating trace for positive returns, before any normal weighting. -/
def supertrace (a b : ℝ) (m : ℕ) : ℝ :=
  ((evenReturn a b) ^ m).trace - ((oddReturn b) ^ m).trace

theorem supertrace_pow (a b : ℝ) (m : ℕ) : supertrace a b m = a ^ m := by
  simp [supertrace, evenReturn, oddReturn, Matrix.diagonal_pow, Fin.sum_univ_two]

theorem untwisted_returns (m : ℕ) : supertrace 1 1 m = 1 := by simp [supertrace_pow]

/-- The externally centered common multiplier fits both positive returns. -/
theorem centered_forward_pair (b : ℝ) :
    supertrace (1 / Real.sqrt 2) b 1 = 1 / Real.sqrt 2 ∧
    supertrace (1 / Real.sqrt 2) b 2 = 1 / 2 := by
  rw [supertrace_pow, supertrace_pow, pow_one, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  exact ⟨rfl, rfl⟩

/-- On the surviving line, a forward multiplier giving the centered value at
log 2 forces a different multiplier at minus log 2 under the inverse return. -/
theorem reverse_mismatch (a : ℝ) (h : a = 1 / Real.sqrt 2) :
    a⁻¹ ≠ 1 / Real.sqrt 2 := by
  subst a
  rw [one_div, inv_inv]
  intro heq
  have hne : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hprod := congrArg (fun x : ℝ => x * Real.sqrt 2) heq
  rw [Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ hne] at hprod
  norm_num at hprod

end Curvy.TwoLabel
