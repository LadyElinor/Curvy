module

public import Curvy.Cubic.Roots
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.Tactic.NormNum.Prime

/-! # Arithmetic Frobenius acting on the three integral roots -/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial Ideal
open scoped Pointwise
noncomputable section

abbrev rational (p : ℕ) : Ideal ℤ := span {(p : ℤ)}

structure Place (K : Type*) [Field K] [NumberField K] (p : ℕ) where
  Q : Ideal (𝓞 K)
  maximal : Q.IsMaximal
  over : Q.LiesOver (rational p)

attribute [instance] Place.maximal Place.over

theorem place_exists (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Nonempty (Place K p) := by
  obtain ⟨Q,h,u⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (rational p)
  exact ⟨⟨Q,h,u⟩⟩

theorem prime229 : Nat.Prime 229 := by norm_num

namespace Place
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} (P : Place K p)

abbrev Res := (𝓞 K) ⧸ P.Q
abbrev red := Ideal.Quotient.mk P.Q

theorem contains : (p : 𝓞 K) ∈ P.Q := by
  have h : (p : ℤ) ∈ P.Q.under ℤ := by rw [← P.Q.over_def (rational p)]; exact subset_span rfl
  rw [Ideal.mem_under] at h
  simpa using h

theorem finite [Fact p.Prime] : Finite P.Res := by
  apply Ring.HasFiniteQuotients.finiteQuotient
  intro h
  have h' := P.contains
  rw [h, Ideal.mem_bot] at h'
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h'

theorem char [Fact p.Prime] : CharP P.Res p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr P.contains)

section
variable [IsGalois ℚ K]

def frob [Fact p.Prime] : Gal(K/ℚ) :=
  let := P.finite
  arithFrobAt ℤ Gal(K/ℚ) P.Q

theorem is_frob [Fact p.Prime] : IsArithFrobAt ℤ P.frob P.Q := by
  let := P.finite
  exact IsArithFrobAt.arithFrobAt ℤ Gal(K/ℚ) P.Q

end

variable (F : Frame K)

def values (i : Fin 3) := P.red (F.r i)

theorem frob_action {σ : Gal(K/ℚ)} (h : IsArithFrobAt ℤ σ P.Q) (i : Fin 3) :
    P.values F (F.action σ i) = P.values F i ^ p := by
  rw [values, F.acted]
  have he := AlgHom.IsArithFrobAt.mk_apply h (F.r i)
  rw [← P.Q.over_def (rational p), Int.card_ideal_quot] at he
  exact he

theorem values_root (i : Fin 3) : f (P.values F i) = 0 := by
  simpa [f, values, map_ofNat] using congrArg P.red (F.root i)

theorem values_factor (t : 𝓞 K) : f (P.red t) =
    (P.red t - P.values F 0)*(P.red t - P.values F 1)*(P.red t - P.values F 2) := by
  simpa [values, f, map_ofNat] using congrArg P.red (F.split t)

theorem injective [Fact p.Prime] (h : p ≠ 229) : Function.Injective (P.values F) := by
  let := P.char
  apply F.separate
  exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime P.Res prime229 h

theorem inertia_action {σ : Gal(K/ℚ)} (h : σ ∈ P.Q.inertia Gal(K/ℚ)) (i : Fin 3) :
    P.values F (F.action σ i) = P.values F i := by
  rw [values, values, F.acted]
  exact Ideal.Quotient.eq.mpr (h (F.r i))

include F in
theorem unramified [IsSplittingField ℚ K poly] [Fact p.Prime] (h : p ≠ 229) :
    P.Q.inertia Gal(K/ℚ) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  change σ = 1
  apply F.faithful
  rw [map_one]
  apply Equiv.ext
  intro i
  exact P.injective F h (P.inertia_action F hσ i)

include F in
theorem unique [IsSplittingField ℚ K poly] [Fact p.Prime] (h : p ≠ 229)
    {σ τ : Gal(K/ℚ)} (hσ : IsArithFrobAt ℤ σ P.Q) (hτ : IsArithFrobAt ℤ τ P.Q) : σ = τ := by
  have hm := IsArithFrobAt.mul_inv_mem_inertia hσ hτ
  rw [P.unramified F h, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

end Place
end
end Curvy.CubicField
