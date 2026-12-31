module

public import Curvy.Cubic.ClassGroupSmallIdeals

/-! # Class number three by Minkowski and explicit principal ideal relations. -/

@[expose] public section
namespace Curvy.CubicClassGroup
open NumberField
open scoped nonZeroDivisors

noncomputable def generator229 : ClassGroup O229 :=
  idealClass (mappedIdeal (P 3 1)) (mappedP_ne_zero 3 1 (by decide))

theorem generator_cube_principal : ((mappedIdeal (P 3 1))^3).IsPrincipal := by
  change ((P 3 1).map integerEquiv.toRingHom ^ 3).IsPrincipal
  rw [← Ideal.map_pow, cube_three]
  exact mappedIdeal_principal _ inferInstance

theorem generator_order : orderOf generator229 = 3 :=
  ideal_class_order _ _ generator_cube_principal (mappedIdeal_nonprincipal _ P31_nonprincipal)

theorem idealClass_mul {I J : Ideal O229} (hI : I ≠ 0) (hJ : J ≠ 0) :
    idealClass (I*J) (mul_ne_zero hI hJ) = idealClass I hI * idealClass J hJ := by
  unfold idealClass
  rw [← map_mul]
  rfl

theorem mappedP_class_relation {p r q s a b : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : P p r * P q s = Ideal.span {coord a b}) :
    idealClass (mappedIdeal (P p r)) (mappedP_ne_zero p r hp) *
      idealClass (mappedIdeal (P q s)) (mappedP_ne_zero q s hq) = 1 := by
  rw [← idealClass_mul]
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  rw [← mappedIdeal_mul, h]
  exact mappedIdeal_principal _ inferInstance

theorem prime_class_in_generator (I : Ideal O229) (hI : I ≠ 0)
    [I.IsMaximal] (hb : I.absNorm ≤ 7) :
    idealClass I hI ∈ Subgroup.zpowers generator229 := by
  have h3 := mappedP_class_relation (by decide : (3 : ℤ) ≠ 0)
    (by decide : (3 : ℤ) ≠ 0) conjugate_three
  have h35 := mappedP_class_relation (by decide : (3 : ℤ) ≠ 0)
    (by decide : (5 : ℤ) ≠ 0) mixed_three_five
  have h5 := mappedP_class_relation (by decide : (5 : ℤ) ≠ 0)
    (by decide : (5 : ℤ) ≠ 0) conjugate_five
  have hm31 : generator229 ∈ Subgroup.zpowers generator229 := Subgroup.mem_zpowers _
  have hm30 : idealClass (mappedIdeal (P 3 0)) (mappedP_ne_zero 3 0 (by decide)) ∈
      Subgroup.zpowers generator229 := by
    rw [eq_inv_of_mul_eq_one_left h3]
    exact (Subgroup.zpowers generator229).inv_mem hm31
  have hm54 : idealClass (mappedIdeal (P 5 4)) (mappedP_ne_zero 5 4 (by decide)) ∈
      Subgroup.zpowers generator229 := by
    rw [eq_inv_of_mul_eq_one_right h35]
    exact (Subgroup.zpowers generator229).inv_mem hm30
  have hm52 : idealClass (mappedIdeal (P 5 2)) (mappedP_ne_zero 5 2 (by decide)) ∈
      Subgroup.zpowers generator229 := by
    rw [eq_inv_of_mul_eq_one_left h5]
    exact (Subgroup.zpowers generator229).inv_mem hm54
  rcases small_maximal_ideal I hb with h | h | h | h | h
  · subst I; exact hm30
  · subst I; exact hm31
  · subst I; exact hm52
  · subst I; exact hm54
  · have hcl : idealClass I hI = 1 := by
      apply (ClassGroup.mk0_eq_one_iff _).mpr
      rw [h]
      exact mappedIdeal_principal _ inferInstance
    rw [hcl]
    exact (Subgroup.zpowers generator229).one_mem

theorem small_ideal_class_in_generator (I : Ideal O229) (hI : I ≠ 0)
    (hb : I.absNorm ≤ 7) :
    idealClass I hI ∈ Subgroup.zpowers generator229 := by
  revert hI hb
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hu =>
    intro hI _
    have he : I = ⊤ := Ideal.isUnit_iff.mp hu
    subst I
    have hcl : idealClass (⊤ : Ideal O229) hI = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr inferInstance
    rw [hcl]
    exact (Subgroup.zpowers generator229).one_mem
  | h₃ J P hJ hp ih =>
    intro _ hb
    have hP := hp.ne_zero
    have hp' : P.IsPrime := Ideal.isPrime_of_prime hp
    let _ : P.IsMaximal := hp'.isMaximal hP
    have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJ)
    have hpa : 0 < P.absNorm := Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hP)
    rw [map_mul] at hb
    have hjb : J.absNorm ≤ 7 := by
      exact le_trans (Nat.le_mul_of_pos_left _ hpa) hb
    have hpb : P.absNorm ≤ 7 := by
      exact le_trans (Nat.le_mul_of_pos_right _ hj) hb
    rw [idealClass_mul hP hJ]
    exact (Subgroup.zpowers generator229).mul_mem (prime_class_in_generator P hP hpb) (ih hJ hjb)

theorem classNumber229 : NumberField.classNumber Field229 = 3 := by
  apply class_number_of_small_ideals degree229 complexPlaces229 discriminant229
    (mappedIdeal (P 3 1)) (mappedP_ne_zero 3 1 (by decide)) generator_cube_principal
    (mappedIdeal_nonprincipal _ P31_nonprincipal)
  intro J hJ
  have hx := small_ideal_class_in_generator J.val
    (mem_nonZeroDivisors_iff_ne_zero.mp J.property) hJ
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  have he := zpow_mod_orderOf generator229 k
  rw [generator_order] at he
  have hb : 0 ≤ k % 3 := Int.emod_nonneg _ (by decide)
  have hb' : k % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  change generator229 ^ (k % 3) = generator229 ^ k at he
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  change _ = 1 ∨ _ = generator229 ∨ _ = generator229 ^ 2
  rcases hcases with h | h | h
  · left
    rw [h,zpow_zero] at he
    exact hk.symm.trans he.symm
  · right; left
    rw [h,zpow_one] at he
    exact hk.symm.trans he.symm
  · right; right
    rw [h,zpow_ofNat] at he
    exact hk.symm.trans he.symm

end Curvy.CubicClassGroup
