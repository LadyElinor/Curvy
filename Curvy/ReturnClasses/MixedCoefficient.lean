module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.Ring

/-! # The mixed coefficient of a two-variable determinant

The inner indeterminate is X and the outer one is Y. Passing to dual
numbers twice discards exactly the ideal (X²,Y²), retaining XY. The
calculation works over any commutative ring, including in characteristic two.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Joint
open Polynomial TrivSqZeroExt
open scoped DualNumber
noncomputable section

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

def polynomial (A B : Matrix I I R) : R[X][X] :=
  (1 - C (X : R[X]) • A.map (fun a => C (C a)) -
    (X : R[X][X]) • B.map (fun b => C (C b))).det

def xy (P : R[X][X]) : R := (P.coeff 1).coeff 1

theorem substitute (A B : Matrix I I R) {S : Type} [CommRing S]
    (f : R[X][X] →+* S) (g : R →+* S) (h : ∀ r, f (C (C r)) = g r) :
    f (polynomial A B) =
      (1 - f (C X) • A.map (⇑g) - f X • B.map (⇑g)).det := by
  rw [polynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.one_apply, apply_ite f, h]
  exact mul_comm _ _

theorem relabel (A B : Matrix I I R) (e : Equiv.Perm I) :
    polynomial (A.submatrix e e) (B.submatrix e e) = polynomial A B := by
  unfold polynomial
  conv_rhs => rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.map_apply, e.injective.eq_iff]

private theorem first (A : Matrix I I R) (x : R) (hx : x^2 = 0) :
    (1 - x • A).det = 1 - A.trace * x := by
  rw [sub_eq_add_neg, ← neg_smul, Matrix.det_one_add_smul, neg_sq, hx,
    mul_zero, add_zero, mul_neg, sub_eq_add_neg]

private theorem square_zero (A B : Matrix I I R) (x y : R) (hx : x^2 = 0) (hy : y^2 = 0) :
    (1 - x • A - y • B).det =
      1 - A.trace * x - B.trace * y + (A.trace * B.trace - (A*B).trace) * x * y := by
  have cancel : (1 - x • A) * (B + x • (A*B)) = B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      smul_add, smul_smul, ← sq, hx, zero_smul, add_zero, add_sub_cancel_right]
  have fac : 1 - x • A - y • B = (1 - x • A) * (1 - y • (B + x • (A*B))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, cancel]
  rw [fac, Matrix.det_mul, first _ x hx, first _ y hy, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  calc
    _ = 1 - A.trace * x - B.trace * y + (A.trace * B.trace - (A*B).trace) * x * y +
        A.trace * (A*B).trace * y * x^2 := by ring
    _ = _ := by rw [hx, mul_zero, add_zero]

private def jet (R : Type) [CommRing R] : R[X] →+* R[ε] where
  toFun P := (P.coeff 0, P.coeff 1)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp only [fst_mk, snd_mk, coeff_one, fst_one, snd_one] <;> simp
  map_add' P Q := Prod.ext (coeff_add P Q 0) (coeff_add P Q 1)
  map_mul' P Q := Prod.ext (mul_coeff_zero P Q) (mul_coeff_one P Q)

private theorem jet_apply (P : R[X]) : jet R P = (P.coeff 0, P.coeff 1) := rfl

private theorem jet_C (r : R) : jet R (C r) = inl r := by
  apply TrivSqZeroExt.ext <;> simp [jet_apply]

private theorem jet_X : jet R X = ε := by
  apply TrivSqZeroExt.ext <;> simp [jet_apply]

private theorem jet_snd (P : R[X]) : snd (jet R P) = P.coeff 1 := rfl

/-- No division by two and no assumption on either trace. -/
theorem xy_polynomial (A B : Matrix I I R) :
    xy (polynomial A B) = A.trace * B.trace - (A*B).trace := by
  let f := (jet R[ε]).comp (mapRingHom (jet R))
  let g : R →+* R[ε][ε] := (inlHom R[ε] R[ε]).comp (inlHom R R)
  have coef (P : R[X][X]) : snd (snd (f P)) = xy P := by
    simp only [f, RingHom.comp_apply, coe_mapRingHom, jet_snd, coeff_map, xy]
  have const (r : R) : f (C (C r)) = g r := by
    simp [f, g, jet_C]
  have hx : f (C X) = inl (ε : R[ε]) := by simp [f, jet_C, jet_X]
  have hy : f X = ε := by simp [f, jet_X]
  have hs : (inl (ε : R[ε]) : R[ε][ε])^2 = 0 := by
    rw [inl_pow, DualNumber.eps_pow_two, inl_zero]
  rw [← coef, substitute (S := R[ε][ε]) A B f g const, hx, hy, square_zero _ _ _ _ hs DualNumber.eps_pow_two,
    ← Matrix.map_mul, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace,
    ← AddMonoidHom.map_trace]
  simp [g]

end
end Curvy.ReturnClasses.Joint
