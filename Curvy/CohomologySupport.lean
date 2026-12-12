module

public import Curvy.OddCohomology
public import Mathlib.Topology.Constructions

/-! # Support conditions at the dyadic fiber

A support closed over the base cannot carry a closed sector missing the
fiber into arbitrarily small collars. On the fiber itself a finite list
of tests detects the kernel of the constant cochain map in degree one.
-/

@[expose] public section

namespace Curvy.CohomologySupport

variable {X Y I : Type*}

/-- It suffices for the projection on the support to be a closed map.
Take X to be the initial collar and W the union of noncentral sectors. -/
theorem remove_closed_sector [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y)
    (y : Y) (K W : Set X) (hk : IsClosedMap (fun x : K => π x.val))
    (hw : IsClosed W) (miss : ∀ x ∈ W, π x ≠ y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∀ x ∈ K, π x ∈ V → x ∉ W := by
  refine ⟨_, (hk _ (hw.preimage continuous_subtype_val)).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact miss x.val hx he
  · intro x hx hv hwx
    exact hv ⟨⟨x, hx⟩, hwx, rfl⟩

open Filter ArithmeticSpecialization

/-- This applies to the filter of all neighborhoods of the fiber. -/
theorem sector_germ_zero (L : Filter X) (ord : X → ℕ) (i : ℕ)
    (hc : ∀ᶠ x in L, ord x = 1) : germMap L (sector ord i) = 0 := by
  apply (Germ.coe_eq (l := L) (f := sector ord i) (g := fun _ => 0)).mpr
  filter_upwards [hc] with x hx
  exact sector_central ord i x hx

variable (D : I → X → X) (b : I → ℚ)

/-- A nonzero constant increment rules out recurrence at the test point. -/
theorem finite_of_recurrence (f : X → ℚ) (h : ∀ p x, f (D p x) - f x = b p)
    (x : X) (B : Finset I) (ht : ∀ p ∉ B, ∃ m : ℕ, 0 < m ∧ f ((D p)^[m] x) = f x) :
    (Function.support b).Finite := by
  apply B.finite_toSet.subset
  intro p hp
  by_contra hpb
  obtain ⟨m, hm, he⟩ := ht p hpb
  have iter (n : ℕ) : f ((D p)^[n] x) - f x = n * b p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ (f ((D p)^[n] x)),
        h, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  have eq := iter m
  rw [he, sub_self] at eq
  exact hp ((mul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))

/-- Finite support gives a primitive by taking the indicated finite sum of heights. -/
theorem height_sum [DecidableEq I] (h : I → X → ℚ)
    (hh : ∀ p q x, h q (D p x) - h q x = if p = q then 1 else 0)
    (hb : (Function.support b).Finite) (p : I) (x : X) :
    (∑ q ∈ hb.toFinset, b q * h q (D p x)) - (∑ q ∈ hb.toFinset, b q * h q x) = b p := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hb.mem_toFinset]
  by_cases hp : b p = 0 <;> simp [Function.support, hp]

/-- For a coefficient space V on which the height and recurrence hypotheses
hold, exactly the finitely supported scalar cocycles die in cohomology. -/
theorem scalar_kernel [DecidableEq I] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (δ : I → Module.End ℚ V) (hc : ∀ p q v, δ p (δ q v) = δ q (δ p v))
    (v : V) (hv : ∀ p, δ p v = 0)
    (eval : X → V →ₗ[ℚ] ℚ) (he : ∀ x, eval x v = 1)
    (hd : ∀ p x u, eval x (δ p u) = eval (D p x) u - eval x u)
    (height : I → V) (hh : ∀ p q, δ p (height q) = if p = q then v else 0)
    (x : X) (recurs : ∀ u : V, ∃ B : Finset I, ∀ p ∉ B, ∃ m : ℕ, 0 < m ∧
      eval ((D p)^[m] x) u = eval x u) :
    OddCohomology.witnessClasses δ hc v hv id b = 0 ↔ (Function.support b).Finite := by
  rw [OddCohomology.witnessClasses, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, ht⟩ := recurs u
    apply finite_of_recurrence D b (fun y => eval y u) _ x B ht
    intro p y
    have hup : δ p u = Function.extend id b 0 p • v := congrFun (congrArg Subtype.val hu) p
    rw [← hd, hup, map_smul, he, smul_eq_mul, mul_one]
    exact Function.injective_id.extend_apply b 0 p
  · intro hb
    refine ⟨∑ q ∈ hb.toFinset, b q • height q, Subtype.ext ?_⟩
    funext p
    change δ p _ = Function.extend id b 0 p • v
    simp only [map_sum, map_smul, hh, smul_ite, smul_zero, Finset.sum_ite_eq, hb.mem_toFinset]
    rw [show Function.extend id b 0 p = b p from Function.injective_id.extend_apply b 0 p]
    by_cases hp : b p = 0 <;> simp [Function.support, hp]

end Curvy.CohomologySupport
