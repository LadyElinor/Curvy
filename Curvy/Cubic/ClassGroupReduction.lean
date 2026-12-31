module

public import Curvy.Cubic.ClassGroupCertificates
public import Mathlib.RingTheory.ClassGroup.Basic

/-! # Explicit conditional bridge to a Mathlib class group

Dedekind-domain structure on the quadratic order and generation by P(3,1)
are honest inputs; this is not a proof of them. The exact order-three
conclusion no longer needs class field theory or a class-number table.
-/

@[expose] public section
namespace Curvy.CubicClassGroup
open scoped nonZeroDivisors

theorem P31_ne_zero : P 3 1 ≠ 0 := by
  intro h
  have hm : coord 3 0 ∈ P 3 1 := Ideal.subset_span (by simp)
  rw [h] at hm
  have he : coord 3 0 = 0 := by simpa using hm
  exact (by decide : coord 3 0 ≠ 0) he

section ClassGroup
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

noncomputable def idealClass (I : Ideal R) (hI : I ≠ 0) : ClassGroup R :=
  ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩

theorem ideal_class_cube (I : Ideal R) (hI : I ≠ 0) (hc : (I^3).IsPrincipal) :
    idealClass I hI ^ 3 = 1 := by
  unfold idealClass
  rw [← map_pow, SubmonoidClass.mk_pow]
  exact (ClassGroup.mk0_eq_one_iff _).mpr hc

theorem ideal_class_ne_one (I : Ideal R) (hI : I ≠ 0) (hn : ¬ I.IsPrincipal) :
    idealClass I hI ≠ 1 := by
  intro h
  exact hn ((ClassGroup.mk0_eq_one_iff _).mp h)

theorem ideal_class_order (I : Ideal R) (hI : I ≠ 0)
    (hc : (I^3).IsPrincipal) (hn : ¬ I.IsPrincipal) :
    orderOf (idealClass I hI) = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (ideal_class_cube I hI hc) (ideal_class_ne_one I hI hn)

/-- A separate generation obligation (e.g. from Minkowski and the small
prime ideals) suffices to compute the cardinality. -/
theorem class_number_of_generation [Fintype (ClassGroup R)]
    (I : Ideal R) (hI : I ≠ 0) (hc : (I^3).IsPrincipal) (hn : ¬ I.IsPrincipal)
    (hgen : ∀ c : ClassGroup R, c = 1 ∨ c = idealClass I hI ∨ c = (idealClass I hI)^2) :
    Fintype.card (ClassGroup R) = 3 := by
  have hd : 3 ∣ Fintype.card (ClassGroup R) := by
    rw [← ideal_class_order I hI hc hn]
    exact orderOf_dvd_card
  let f : Fin 3 → ClassGroup R := fun i => (idealClass I hI) ^ i.val
  have hs : Function.Surjective f := by
    intro c
    rcases hgen c with rfl | rfl | rfl
    · exact ⟨0,by simp [f]⟩
    · exact ⟨1,by simp [f]⟩
    · exact ⟨2,by rfl⟩
  have hu : Fintype.card (ClassGroup R) ≤ 3 := by
    simpa using Fintype.card_le_of_surjective f hs
  have hp : 0 < Fintype.card (ClassGroup R) := Fintype.card_pos
  omega

end ClassGroup
end Curvy.CubicClassGroup
