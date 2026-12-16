module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local de Rham coefficient factors for a dilation

On the real line, pullback on polynomial functions and one-forms commutes with the
differential. Their actions on the coefficient fibers at zero give the alternating
numerator in the fixed-point calculation. In two real dimensions the degree-one
action is the transpose and the degree-two action is the determinant. These
compute the finite-dimensional local expressions for a chosen de Rham model.
Identifying its coefficient directions with an arithmetic trace is a separate step.
-/

@[expose] public section

namespace Curvy.RelativeComplex

open Polynomial
open scoped Matrix

noncomputable section

/-- Pullback of a polynomial function by x ↦ a*x. -/
def pullbackFunction (a : ℝ) (f : ℝ[X]) : ℝ[X] := f.comp (C a * X)

/-- Pullback of the polynomial coefficient of the one-form f dx. -/
def pullbackOneForm (a : ℝ) (f : ℝ[X]) : ℝ[X] := C a * pullbackFunction a f

theorem pullback_commutes_derivative (a : ℝ) (f : ℝ[X]) :
    derivative (pullbackFunction a f) = pullbackOneForm a (derivative f) := by
  simp [pullbackFunction, pullbackOneForm, derivative_comp]

/-- On the two coefficient fibers over the fixed point, the scalar multipliers
are respectively one and a. -/
theorem line_fiber_actions (a : ℝ) (f : ℝ[X]) :
    (pullbackFunction a f).eval 0 = f.eval 0 ∧
    (pullbackOneForm a f).eval 0 = a * f.eval 0 := by
  simp [pullbackFunction, pullbackOneForm, eval_comp]

/-- Alternating trace on the coefficient fibers, divided by the absolute
Jacobian of the displacement at zero. -/
def lineIndex (a : ℝ) : ℝ :=
  ((pullbackFunction a 1).eval 0 - (pullbackOneForm a 1).eval 0) / |1 - a|

theorem lineIndex_eq (a : ℝ) : lineIndex a = (1 - a) / |1 - a| := by
  simp [lineIndex, (line_fiber_actions a 1).1, (line_fiber_actions a 1).2]

/-- Pulling a constant area form back along A multiplies its value by det A:
B has the two input tangent vectors as columns. -/
theorem area_pullback (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).det = A.det * B.det := Matrix.det_mul A B

/-- The de Rham alternating trace in dimension two. Degree zero fixes scalars,
degree one pulls back covectors by the transpose, and degree two scales area. -/
def planeNumerator (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  1 - A.transpose.trace + A.det

theorem planeNumerator_eq_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planeNumerator A = (1 - A).det := by
  simp [planeNumerator, Matrix.trace_transpose, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The scalar derivative on both real coordinates of a complex coordinate. -/
def planeDilation (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, a]

/-- The fixed-point expression for plane de Rham coefficients. -/
def planeIndex (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  planeNumerator A / |(1 - A).det|

private theorem scalar_displacement_det (a : ℝ) :
    (1 - planeDilation a).det = (1 - a) ^ 2 := by
  simp [planeDilation, Matrix.det_fin_two, pow_two]

theorem scalar_plane_index {a : ℝ} (ha : a ≠ 1) : planeIndex (planeDilation a) = 1 := by
  have hpos : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha.symm)
  rw [planeIndex, planeNumerator_eq_det, scalar_displacement_det, abs_of_pos hpos, div_self hpos.ne']

/-- The involution acting as minus the identity on a complex coordinate
can be inserted in the return before taking the local index. -/
theorem two_lift_average {a : ℝ} (ha : 0 < a) (hfixed : a ≠ 1) :
    (planeIndex (planeDilation a) + planeIndex (planeDilation (-a))) / 2 = 1 := by
  have hneg : -a < 1 := (neg_neg_of_pos ha).trans zero_lt_one
  rw [scalar_plane_index hfixed, scalar_plane_index hneg.ne]
  norm_num

/-- The graded traces on degrees zero, one and two. Multiplying these
polynomials is tensoring the coefficient spaces with their total grading. -/
def planeTracePolynomial (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ[X] :=
  1 + C A.transpose.trace * X + C A.det * X ^ 2

theorem planeTracePolynomial_eval (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeTracePolynomial A).eval (-1) = planeNumerator A := by
  simp [planeTracePolynomial, planeNumerator, sub_eq_add_neg]

/-- On a finite family of regular plane blocks, the total graded trace at -1
divided by the absolute determinant of the full block displacement is one
provided each displacement preserves orientation. This includes the empty family. -/
theorem finite_plane_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i, 0 < (1 - A i).det) :
    (∏ i, planeTracePolynomial (A i)).eval (-1) / |(1 - Matrix.blockDiagonal A).det| = 1 := by
  have hblock : 1 - Matrix.blockDiagonal A =
      Matrix.blockDiagonal ((1 : ι → Matrix (Fin 2) (Fin 2) ℝ) - A) := by
    rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_one]
  have hprod : 0 < ∏ i, (1 - A i).det := Finset.prod_pos fun i _ ↦ hA i
  simp only [eval_prod, planeTracePolynomial_eval, planeNumerator_eq_det, hblock,
    Matrix.det_blockDiagonal, Pi.sub_apply, Pi.one_apply, abs_of_pos hprod, div_self hprod.ne']

theorem finite_scalar_plane_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, a i ≠ 1) :
    (∏ i, planeTracePolynomial (planeDilation (a i))).eval (-1) /
      |(1 - Matrix.blockDiagonal (fun i ↦ planeDilation (a i))).det| = 1 := by
  apply finite_plane_index
  intro i
  rw [scalar_displacement_det]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ha i).symm)

/-- At every positive dyadic repetition, the real logarithmic line contributes
opposite indices in the two directions. Including the second real coordinate
of the complex logarithm gives index one in both directions. -/
theorem dyadic_indices (m : ℕ) (hm : 0 < m) :
    let a := (2 : ℝ) ^ m
    (lineIndex a = -1 ∧ lineIndex a⁻¹ = 1) ∧
      (planeIndex (planeDilation a) = 1 ∧ planeIndex (planeDilation a⁻¹) = 1) := by
  dsimp only
  let a := (2 : ℝ) ^ m
  have ha : 1 < a := one_lt_pow₀ (by norm_num) hm.ne'
  have hb : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  change (lineIndex a = -1 ∧ lineIndex a⁻¹ = 1) ∧ _
  refine ⟨⟨?_, ?_⟩, scalar_plane_index ha.ne', scalar_plane_index hb.ne⟩
  · rw [lineIndex_eq, abs_of_neg (sub_neg.mpr ha), div_neg, div_self (sub_ne_zero.mpr ha.ne)]
  · rw [lineIndex_eq, abs_of_pos (sub_pos.mpr hb), div_self (sub_ne_zero.mpr hb.ne')]

end

end Curvy.RelativeComplex
