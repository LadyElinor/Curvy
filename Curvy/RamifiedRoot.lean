module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The divided trace at a square-root step over 2

A step adjoining t with t²=q has basis (1,t) even when 2 is not invertible.
Its regular trace is twice the constant coefficient. Reducing the divided trace
to the full special fiber is possible, but factoring it through evaluation at
the unique geometric root above q=1 in characteristic two is impossible.
-/

@[expose] public section

namespace Curvy.RamifiedRoot

open QuadraticAlgebra
open scoped Matrix

variable {R : Type*} [CommRing R] {q : R}

/-- The integral extension of half the regular trace, defined over any base. -/
abbrev dividedTrace (q : R) : QuadraticAlgebra R q 0 →ₗ[R] R := reₗ q 0

/-- Columns are the coordinates of x and x*t in the basis (1,t). -/
theorem multiplication_matrix (x : QuadraticAlgebra R q 0) :
    Algebra.leftMulMatrix (basis q 0) x = !![x.re, q * x.im; x.im, x.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.leftMulMatrix_eq_repr_mul]

theorem regular_trace (x : QuadraticAlgebra R q 0) :
    Algebra.trace R (QuadraticAlgebra R q 0) x = 2 * dividedTrace q x := by
  rw [Algebra.trace_eq_matrix_trace (basis q 0), multiplication_matrix, Matrix.trace_fin_two]
  simp [dividedTrace, two_mul]

/-- The base embeds as the constant summand. -/
theorem dividedTrace_retracts (r : R) :
    dividedTrace q (algebraMap R (QuadraticAlgebra R q 0) r) = r := rfl

/-- Over a base without additive 2-torsion, the deck symmetry t ↦ −t
forces the divided trace among all unital linear retractions. -/
theorem unique_deck_invariant (h₂ : ∀ r : R, r + r = 0 → r = 0)
    (L : QuadraticAlgebra R q 0 →ₗ[R] R) (h₁ : L 1 = 1)
    (hinv : ∀ x, L (star x) = L x) : L = dividedTrace q := by
  let t : QuadraticAlgebra R q 0 := omega
  have ht : star t = -t := by ext <;> simp [t]
  have hneg := hinv t
  rw [ht, map_neg] at hneg
  have hzero : L t = 0 := h₂ _ (neg_eq_iff_add_eq_zero.mp hneg)
  apply LinearMap.ext
  intro x
  calc
    L x = L (x.re • 1 + x.im • t) := congrArg L (re_smul_add_im_smul x).symm
    _ = dividedTrace q x := by simp [h₁, hzero, dividedTrace]

/-- Reduction of the coefficients and evaluation of t at 1. This is defined
whenever q maps to 1, including the integer q=3 in the first tower step. -/
def residueAtOne (φ : R →+* ZMod 2) (hq : φ q = 1) : QuadraticAlgebra R q 0 →+* ZMod 2 where
  toFun x := φ x.re + φ x.im
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by simp [hq]; ring

/-- No function of the reduced point can recover the residue of the divided
trace on all sections: 1 and t evaluate equally but have different traces. -/
theorem no_reduced_descent (φ : R →+* ZMod 2) (hq : φ q = 1) :
    ¬ ∃ F : ZMod 2 → ZMod 2, ∀ x, F (residueAtOne φ hq x) = φ (dividedTrace q x) := by
  rintro ⟨F, hF⟩
  have h₁ : F 1 = 1 := by simpa using hF 1
  have hω : F 1 = 0 := by
    simpa [residueAtOne, dividedTrace] using hF (omega : QuadraticAlgebra R q 0)
  exact one_ne_zero (h₁.symm.trans hω)

/-- In the first integral step t²=3, reduction at (2,t−1) already fails. -/
theorem no_reduced_descent_at_three :
    let φ := Int.castRingHom (ZMod 2)
    ¬ ∃ F : ZMod 2 → ZMod 2, ∀ x : QuadraticAlgebra ℤ 3 0,
      F (residueAtOne φ (by decide : φ 3 = 1) x) = φ (dividedTrace 3 x) :=
  no_reduced_descent _ _

/-- The ordinary regular trace reduces to zero on the whole characteristic-two fiber. -/
theorem special_regular_trace (q : ZMod 2) (x : QuadraticAlgebra (ZMod 2) q 0) :
    Algebra.trace (ZMod 2) _ x = 0 := by
  rw [regular_trace, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Over the reduced dyadic base, t−1 is a nonzero nilpotent. The divided
trace takes it to 1, so its image survives reduction. -/
theorem nilpotent_witness :
    let ε := (omega : QuadraticAlgebra (ZMod 2) 1 0) - 1
    ε ≠ 0 ∧ ε ^ 2 = 0 ∧ dividedTrace (1 : ZMod 2) ε = 1 := by
  dsimp only
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have heq := congrArg QuadraticAlgebra.im h
    simp at heq
  · ext <;> norm_num [pow_two] <;> decide
  · change (0 : ZMod 2) - 1 = 1
    decide

end Curvy.RamifiedRoot
