module

public import Curvy.OddCohomology

/-! # Eliminating a power difference in any degree

With one distinguished generator, write the cochain differential as
(a,b) ↦ (d a, Δ a − d b). A right inverse commuting with the other
directions reduces the calculation to the kernel of Δ. No assumption
on the dimension of the coefficients is needed.
-/

@[expose] public section

namespace Curvy.KoszulReduction

open Finset

variable {X : Type*} (D : X → X) (h : X → ℕ) (J : (X → ℚ) → (X → ℚ))

/-- On a finite-height locus, predecessor summation is pointwise finite.
The height need not be bounded uniformly on the section. -/
def primitive (f : X → ℚ) (x : X) : ℚ :=
  ∑ k ∈ range (h x), J^[k+1] f x

theorem primitive_difference (hd : ∀ x, h (D x) = h x + 1)
    (hj : ∀ f x, J f (D x) = f x) (f : X → ℚ) (x : X) :
    primitive h J f (D x) - primitive h J f x = f x := by
  unfold primitive
  rw [hd, sum_range_succ']
  simp only [Function.iterate_succ_apply' J _ f, hj, Function.iterate_zero_apply,
    add_sub_cancel_left]

/-- Commutation with other generators uses a common domain for all
predecessor depths in the sum. -/
theorem primitive_commute (T : X → X) (ht : ∀ x, h (T x) = h x)
    (hj : ∀ f, J (f ∘ T) = J f ∘ T) (f : X → ℚ) :
    primitive h J (f ∘ T) = primitive h J f ∘ T := by
  have he (n : ℕ) : J^[n] (f ∘ T) = J^[n] f ∘ T := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hj, Function.iterate_succ_apply']
  funext x
  simp only [primitive, Function.comp_apply, ht, he]

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable (d : U →ₗ[ℚ] V) (δ : Module.End ℚ U) (Δ : Module.End ℚ V)
  (R : Module.End ℚ U)

/-- A cycle (a,b) is cohomologous to (a − d R b,0) in the kernel complex. -/
theorem reduce_cycle (e : V →ₗ[ℚ] W) (ed : ∀ x, e (d x) = 0)
    (comm : ∀ x, Δ (d x) = d (δ x)) (right : ∀ x, δ (R x) = x)
    (a : V) (b : U) (ha : e a = 0) (hb : Δ a = d b) :
    e (a - d (R b)) = 0 ∧ Δ (a - d (R b)) = 0 ∧ b - δ (R b) = 0 := by
  simp only [map_sub, ed, ha, hb, comm, right, sub_self, and_self]

/-- A cycle in the kernel that was exact before reduction is still exact.
Project a primitive to the kernel by subtracting Rδ. -/
theorem reduce_boundary (S : Module.End ℚ V)
    (comm : ∀ x, Δ (d x) = d (δ x)) (right : ∀ x, δ (R x) = x)
    (compat : ∀ x, S (d x) = d (R x))
    (a : V) (ha : Δ a = 0) (x : U) (hx : d x = a) :
    δ (x - R (δ x)) = 0 ∧ d (x - R (δ x)) = a := by
  rw [map_sub, right, sub_self, map_sub, ← compat, ← comm, hx, ha, map_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- With a nonzero scalar difference, every cycle is the boundary
of (c⁻¹ b,0). This includes the positive-degree angular subcomplex. -/
theorem scalar_boundary (c : ℚ) (hc : c ≠ 0) (a : V) (b : U) (h : c • a = d b) :
    d (c⁻¹ • b) = a ∧ c • (c⁻¹ • b) = b := by
  rw [map_smul, ← h, inv_smul_smul₀ hc, smul_inv_smul₀ hc]
  exact ⟨rfl, rfl⟩

end Curvy.KoszulReduction
