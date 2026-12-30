module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Removing the transient cells of a finite transfer

A deterministic map that sends every cell to a common point after d
steps contributes one copy of the fibre determinant. Factor through
its image and exchange the two rectangular factors at each step.
-/

@[expose] public section
namespace Curvy.Frobenius
open Matrix Kronecker

variable {R α β γ ι : Type*} [CommRing R]

/-- Pullback along a finite map, allowing different source and target sets. -/
def pullback [DecidableEq β] (f : α → β) : Matrix α β R :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem pullback_comp [Fintype β] [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) :
    pullback f * pullback g = (pullback (g ∘ f) : Matrix α γ R) := by
  ext i j
  simp only [pullback, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.comp_apply]

variable [Fintype ι] [DecidableEq ι]

/-- A finite contraction can have arbitrarily long transient chains. -/
theorem det_contraction (A : Matrix ι ι R) (d : ℕ)
    [Fintype α] [DecidableEq α] (f : α → α) (c : α) (h : ∀ i, f^[d] i = c) :
    det (1 - pullback f ⊗ₖ A) = det (1 - A) := by
  induction d generalizing α with
  | zero =>
    have h0 : ∀ i : α, i = c := h
    have hu (i j : α) : i = j := (h0 i).trans (h0 j).symm
    let e : α × ι ≃ ι :=
      { toFun := Prod.snd
        invFun := fun j => (c, j)
        left_inv := fun ⟨i, j⟩ => Prod.ext (hu c i) rfl
        right_inv := fun _ => rfl }
    rw [← det_submatrix_equiv_self e (1 - A)]
    congr 1
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.kronecker_apply]
    change (1 : Matrix (α × ι) (α × ι) R) (i, j) (k, l) -
      (if f i = k then (1 : R) else 0) * A j l = (1 : Matrix ι ι R) j l - A j l
    rw [ite_eq_left (hu (f i) k), one_mul]
    simp [Matrix.one_apply, hu i k]
  | succ d ih =>
    classical
    let q : α → Set.range f := Set.rangeFactorization f
    let v : Set.range f → α := Subtype.val
    have split : pullback f ⊗ₖ A =
        (pullback q ⊗ₖ (1 : Matrix ι ι R)) * (pullback v ⊗ₖ A) := by
      rw [← mul_kronecker_mul, pullback_comp, one_mul]
      rfl
    have hc : c ∈ Set.range f :=
      ⟨f^[d] c, by rw [← Function.iterate_succ_apply' f d c, h]⟩
    rw [split, det_one_sub_mul_comm, ← mul_kronecker_mul, pullback_comp, mul_one]
    apply ih (q ∘ v) ⟨c, hc⟩
    have hi (j : Set.range f) (m : ℕ) : v ((q ∘ v)^[m] j) = f^[m] (v j) := by
      induction m with
      | zero => rfl
      | succ m hm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f, ← hm]
        rfl
    rintro ⟨_, a, rfl⟩
    apply Subtype.ext
    change v ((q ∘ v)^[d] ⟨f a, a, rfl⟩) = c
    rw [hi]
    exact (Function.iterate_succ_apply f d a).symm.trans (h a)

theorem tensor_power [Fintype α] [DecidableEq α] (T : Matrix α α R)
    (A : Matrix ι ι R) (m : ℕ) :
    (T ⊗ₖ A) ^ m = (T ^ m) ⊗ₖ (A ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | succ m ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

end Curvy.Frobenius
