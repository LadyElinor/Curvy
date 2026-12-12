module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Field.Rat

/-! # The universal quotient for a pair of exact returns

If F ∘ J = id, the part of a coefficient space killed by some finite power
of F is stable under both maps. Modulo this subspace the returns are inverse.
Any linear comparison to an injective forward return factors uniquely here.
-/

@[expose] public section

namespace Curvy.ReversibleQuotient

variable {M A : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup A] [Module ℚ A]
variable (F J : Module.End ℚ M)

theorem power_zero_of_le {x : M} {n k : ℕ} (h : (F ^ n) x = 0) (hnk : n ≤ k) :
    (F ^ k) x = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [Nat.add_comm, pow_add, mul_apply_eq_comp, h, map_zero]

/-- The exponent may depend on the vector. -/
def transient : Submodule ℚ M where
  carrier := {x | ∃ n : ℕ, (F ^ n) x = 0}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, by rw [map_add, power_zero_of_le F hi (le_max_left _ _),
      power_zero_of_le F hj (le_max_right _ _), add_zero]⟩
  smul_mem' := by
    rintro a x ⟨i, hi⟩
    exact ⟨i, by rw [map_smul, hi, smul_zero]⟩

theorem transient_forward : transient F ≤ (transient F).comap F := by
  rintro x ⟨n, hn⟩
  exact ⟨n, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
    hn, map_zero]⟩

theorem transient_reverse (hj : ∀ x, F (J x) = x) :
    transient F ≤ (transient F).comap J := by
  rintro x ⟨n, hn⟩
  exact ⟨n+1, by rw [pow_succ, mul_apply_eq_comp, hj, hn]⟩

/-- The forward and supported reverse operators become mutually inverse. -/
def reversible (hj : ∀ x, F (J x) = x) : (M ⧸ transient F) ≃ₗ[ℚ] (M ⧸ transient F) :=
  LinearEquiv.ofLinearMap
    ((transient F).mapQ _ F (transient_forward F))
    ((transient F).mapQ _ J (transient_reverse F J hj))
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := (transient F).mkQ_surjective z
      change Submodule.Quotient.mk (F (J x)) = Submodule.Quotient.mk x
      rw [hj])
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := (transient F).mkQ_surjective z
      apply (Submodule.Quotient.eq (transient F) (x := J (F x)) (y := x)).2
      exact ⟨1, by rw [pow_one, map_sub, hj, sub_self]⟩)

theorem reversible_forward (hj : ∀ x, F (J x) = x) (x : M) :
    reversible F J hj ((transient F).mkQ x) = (transient F).mkQ (F x) := rfl

theorem reversible_reverse (hj : ∀ x, F (J x) = x) (x : M) :
    (reversible F J hj).symm ((transient F).mkQ x) = (transient F).mkQ (J x) := rfl

theorem kills_transient (q : M →ₗ[ℚ] A) (U : A → A) (hi : Function.Injective U)
    (hf : Function.Semiconj q F U) : transient F ≤ LinearMap.ker q := by
  rintro x ⟨n, hn⟩
  rw [pow_apply_eq_iterate] at hn
  change q x = 0
  rw [← q.map_zero]
  apply hi.iterate n
  rw [← hf.iterate_right n, ← hf.iterate_right n, hn, ← pow_apply_eq_iterate, map_zero (F ^ n)]

/-- This quotient is universal even if the target's forward map is only injective. -/
theorem factor_unique (q : M →ₗ[ℚ] A) (U : A → A) (hi : Function.Injective U)
    (hf : Function.Semiconj q F U) :
    ∃! g : (M ⧸ transient F) →ₗ[ℚ] A, ∀ x, g ((transient F).mkQ x) = q x := by
  refine ⟨(transient F).liftQ q (kills_transient F q U hi hf), fun _ => rfl, ?_⟩
  intro g hg
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (transient F).mkQ_surjective z
  exact hg x

/-- An injective observation of modules commuting with the forward return
remains injective after passage to the reversible quotients. -/
theorem survives_embedding (G : Module.End ℚ A) (i : M →ₗ[ℚ] A)
    (hi : Function.Injective i) (hf : Function.Semiconj i F G) (x : M) :
    i x ∈ transient G ↔ x ∈ transient F := by
  change (∃ n : ℕ, (G ^ n) (i x) = 0) ↔ ∃ n : ℕ, (F ^ n) x = 0
  apply exists_congr
  intro n
  rw [pow_apply_eq_iterate, ← hf.iterate_right n, pow_apply_eq_iterate, ← i.map_zero, hi.eq_iff]

end Curvy.ReversibleQuotient
