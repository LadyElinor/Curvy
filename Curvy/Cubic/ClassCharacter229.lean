module

public import Curvy.Cubic.ClassNumber229
public import Curvy.Cubic.ClassGroupLocalFactors
public import Curvy.Cubic.Products
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The concrete class character and its rational-prime factors

The character is built on the actual class group, with the generator sent to
a primitive third root of unity. No Artin reciprocity or Hecke continuation
is assumed here. The split-place formula uses inverse ideal classes; the
identification of the type at every rational prime is a separate obligation.
-/

@[expose] public section
namespace Curvy.CubicClassGroup
open NumberField
open scoped nonZeroDivisors

theorem generator_spans (c : ClassGroup O229) : c ∈ Subgroup.zpowers generator229 := by
  have h : Subgroup.zpowers generator229 = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, generator_order, Nat.card_eq_fintype_card]
    exact classNumber229.symm
  rw [h]
  exact Subgroup.mem_top c

theorem generator_cases (c : ClassGroup O229) :
    c = 1 ∨ c = generator229 ∨ c = generator229^2 := by
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (generator_spans c))
  have he := pow_mod_orderOf generator229 k
  rw [generator_order] at he
  have hb : k % 3 < 3 := Nat.mod_lt _ (by decide)
  have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [← hk, ← he]
  rcases hc with h | h | h <;> simp [h]

noncomputable def zeta229 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem zeta229_primitive : IsPrimitiveRoot zeta229 3 := by
  simpa [zeta229] using Complex.isPrimitiveRoot_exp 3 (by decide)

noncomputable def zetaUnit229 : ℂˣ :=
  Units.mk0 zeta229 (zeta229_primitive.ne_zero (by decide))

theorem zetaUnit_order : orderOf zetaUnit229 = 3 := by
  rw [← orderOf_units]
  exact zeta229_primitive.eq_orderOf.symm

/-- The nontrivial unramified class character, normalized at P(3,1). -/
noncomputable def character229 : ClassGroup O229 →* ℂˣ :=
  monoidHomOfForallMemZpowers generator_spans
    (by rw [zetaUnit_order, generator_order] : orderOf zetaUnit229 ∣ orderOf generator229)

theorem character_generator : character229 generator229 = zetaUnit229 :=
  monoidHomOfForallMemZpowers_apply_gen _ _

noncomputable def characterValue229 : ClassGroup O229 →* ℂ :=
  (Units.coeHom ℂ).comp character229

theorem value_generator : characterValue229 generator229 = zeta229 := by
  change (character229 generator229 : ℂ) = zeta229
  rw [character_generator]
  rfl

theorem value_eq_one_iff (c : ClassGroup O229) :
    characterValue229 c = 1 ↔ c = 1 := by
  constructor
  · intro h
    rcases generator_cases c with rfl | rfl | rfl
    · rfl
    · rw [value_generator] at h
      exact False.elim (zeta229_primitive.ne_one (by decide) h)
    · rw [map_pow, value_generator] at h
      exact False.elim (zeta229_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide) h)
  · rintro rfl
    exact map_one _

theorem character_nontrivial : characterValue229 generator229 ≠ 1 := by
  rw [value_generator]
  exact zeta229_primitive.ne_one (by decide)

theorem value_cube (c : ClassGroup O229) : characterValue229 c ^ 3 = 1 := by
  have hc : c ^ 3 = 1 := by
    have h := pow_card_eq_one (x := c)
    change c ^ NumberField.classNumber Field229 = 1 at h
    simpa only [classNumber229] using h
  rw [← map_pow, hc, map_one]

theorem value_inv_product (c : ClassGroup O229) :
    characterValue229 c * characterValue229 c⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The class of an actual nonzero mapped two-generator ideal. -/
noncomputable def primeClass229 (p r : ℤ) (hp : p ≠ 0) : ClassGroup O229 :=
  idealClass (mappedIdeal (P p r)) (mappedP_ne_zero p r hp)

theorem class31 : primeClass229 3 1 (by decide) = generator229 := rfl

theorem class30 : primeClass229 3 0 (by decide) = generator229⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (mappedP_class_relation (by decide : (3 : ℤ) ≠ 0) (by decide : (3 : ℤ) ≠ 0)
      conjugate_three)

theorem class54 : primeClass229 5 4 (by decide) = generator229 := by
  have h := mappedP_class_relation (by decide : (3 : ℤ) ≠ 0) (by decide : (5 : ℤ) ≠ 0)
    mixed_three_five
  change primeClass229 3 0 (by decide) * primeClass229 5 4 (by decide) = 1 at h
  rw [class30] at h
  simpa using eq_inv_of_mul_eq_one_right h

theorem class52 : primeClass229 5 2 (by decide) = generator229⁻¹ := by
  have h := mappedP_class_relation (by decide : (5 : ℤ) ≠ 0) (by decide : (5 : ℤ) ≠ 0)
    conjugate_five
  change primeClass229 5 2 (by decide) * primeClass229 5 4 (by decide) = 1 at h
  rw [class54] at h
  exact eq_inv_of_mul_eq_one_left h

/-- A residue root and the norm gcd certify the actual prime ideal,
not merely a class label in a three-element model. -/
theorem residue_prime_norm (p : ℕ) (hp : p.Prime) (r : ℤ)
    (hr : (r : ZMod p)*(r : ZMod p) = (r : ZMod p)+57)
    (hg : Nat.gcd (qnorm (p : ℤ) 0).natAbs (qnorm (-r) 1).natAbs = p) :
    (mappedIdeal (P (p : ℤ) r)).absNorm = p := by
  let f : Order229 →ₐ[ℤ] ZMod p := QuadraticAlgebra.lift ⟨r, by simpa [add_comm] using hr⟩
  let g : O229 →+* ZMod p := f.toRingHom.comp integerEquiv.symm.toRingHom
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(n : O229), map_intCast g n⟩
  have hn : (RingHom.ker g).absNorm = p := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]
  have h1 : integerEquiv (coord (p : ℤ) 0) ∈ RingHom.ker g := by
    change g (integerEquiv (coord (p : ℤ) 0)) = 0
    rw [show coord (p : ℤ) 0 = (p : Order229) by ext <;> simp [coord], map_natCast, map_natCast]
    exact ZMod.natCast_self p
  have h2 : integerEquiv (coord (-r) 1) ∈ RingHom.ker g := by
    change g (integerEquiv (coord (-r) 1)) = 0
    change f (integerEquiv.symm (integerEquiv (coord (-r) 1))) = 0
    rw [AlgEquiv.symm_apply_apply]
    simp [f, QuadraticAlgebra.lift, coord]
  have he := mappedP_eq_of_norm (RingHom.ker g) (p : ℤ) r
    (by exact_mod_cast hp.ne_zero) (by simpa using hn) (mappedP_le h1 h2)
    (by simpa using hg)
  rw [← he, hn]

theorem norm30 : (mappedIdeal (P 3 0)).absNorm = 3 :=
  residue_prime_norm 3 (by decide) 0 (by decide) (by decide)

theorem norm31 : (mappedIdeal (P 3 1)).absNorm = 3 :=
  residue_prime_norm 3 (by decide) 1 (by decide) (by decide)

theorem norm52 : (mappedIdeal (P 5 2)).absNorm = 5 :=
  residue_prime_norm 5 (by decide) 2 (by decide) (by decide)

theorem norm54 : (mappedIdeal (P 5 4)).absNorm = 5 :=
  residue_prime_norm 5 (by decide) 4 (by decide) (by decide)

theorem residue_prime {I : Ideal O229} {p : ℕ} (hp : p.Prime)
    (hn : I.absNorm = p) : I.IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [hn, Nat.irreducible_iff_prime]
  exact Nat.prime_iff.mp hp

theorem split_three_ideals :
    (mappedIdeal (P 3 0)).IsPrime ∧ (mappedIdeal (P 3 1)).IsPrime ∧
    mappedIdeal (P 3 0) * mappedIdeal (P 3 1) = mappedIdeal (Ideal.span {coord 3 0}) := by
  refine ⟨residue_prime (by decide) norm30, residue_prime (by decide) norm31, ?_⟩
  rw [← mappedIdeal_mul, conjugate_three]

theorem split_five_ideals :
    (mappedIdeal (P 5 2)).IsPrime ∧ (mappedIdeal (P 5 4)).IsPrime ∧
    mappedIdeal (P 5 2) * mappedIdeal (P 5 4) = mappedIdeal (Ideal.span {coord 5 0}) := by
  refine ⟨residue_prime (by decide) norm52, residue_prime (by decide) norm54, ?_⟩
  rw [← mappedIdeal_mul, conjugate_five]

theorem generator_ne_inv : generator229 ≠ generator229⁻¹ := by
  intro h
  have h2 : generator229^2 = 1 := by
    rw [pow_two]
    nth_rw 1 [h]
    exact inv_mul_cancel _
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [generator_order] at hd
  omega

theorem split_three_distinct : mappedIdeal (P 3 0) ≠ mappedIdeal (P 3 1) := by
  intro h
  have hc : primeClass229 3 0 (by decide) = primeClass229 3 1 (by decide) := by
    unfold primeClass229 idealClass
    congr 1
    exact Subtype.ext h
  rw [class30, class31] at hc
  exact generator_ne_inv hc.symm

theorem split_five_distinct : mappedIdeal (P 5 2) ≠ mappedIdeal (P 5 4) := by
  intro h
  have hc : primeClass229 5 2 (by decide) = primeClass229 5 4 (by decide) := by
    unfold primeClass229 idealClass
    congr 1
    exact Subtype.ext h
  rw [class52, class54] at hc
  exact generator_ne_inv hc.symm

theorem norm2 : (mappedIdeal (Ideal.span {coord 2 0})).absNorm = 4 := by
  rw [mapped_absNorm_span]
  decide

theorem inert_two_maximal : (mappedIdeal (Ideal.span {coord 2 0})).IsMaximal := by
  let J := mappedIdeal (Ideal.span {coord 2 0})
  have hj : J ≠ ⊤ := by
    intro h
    have h' : J.absNorm = 4 := norm2
    rw [h, Ideal.absNorm_top] at h'
    omega
  obtain ⟨I, hi, hle⟩ := J.exists_le_maximal hj
  let _ := hi
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hJ : J.absNorm = 4 := norm2
  rw [hJ] at hd
  have hb : I.absNorm ≤ 7 := le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
  rcases small_maximal_ideal I hb with h | h | h | h | h
  · rw [h, norm30] at hd; omega
  · rw [h, norm31] at hd; omega
  · rw [h, norm52] at hd; omega
  · rw [h, norm54] at hd; omega
  · rwa [← h]

theorem inert_two_ne_zero : mappedIdeal (Ideal.span {coord 2 0}) ≠ 0 := by
  intro h
  have hn := norm2
  rw [h, map_zero] at hn
  omega

theorem inert_two_class (h : mappedIdeal (Ideal.span {coord 2 0}) ≠ 0) :
    idealClass (mappedIdeal (Ideal.span {coord 2 0})) h = 1 :=
  (ClassGroup.mk0_eq_one_iff _).mpr (mappedIdeal_principal _ inferInstance)

/-- The bad prime is generated by the actual square root of 229. -/
theorem ramified_principal : P 229 115 = Ideal.span {coord (-1) 2} := by
  apply le_antisymm
  · rw [P]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton'.mpr ⟨coord (-1) 2, by decide⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨coord 1 (-1), by decide⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hp : coord 229 0 ∈ P 229 115 := Ideal.subset_span (by simp)
    have hw : coord (-115) 1 ∈ P 229 115 := Ideal.subset_span (by simp)
    rw [show coord (-1) 2 = coord 229 0 + coord 2 0 * coord (-115) 1 by decide]
    exact (P 229 115).add_mem hp ((P 229 115).mul_mem_left _ hw)

theorem ramified_norm : (mappedIdeal (P 229 115)).absNorm = 229 := by
  rw [ramified_principal, mapped_absNorm_span]
  decide

theorem ramified_prime : (mappedIdeal (P 229 115)).IsPrime := by
  exact residue_prime Curvy.CubicField.prime229 ramified_norm

theorem ramified_square :
    (mappedIdeal (P 229 115))^2 = mappedIdeal (Ideal.span {coord 229 0}) := by
  rw [ramified_principal, mappedIdeal_span, Ideal.span_singleton_pow, mappedIdeal_span, ← map_pow]
  rw [show coord (-1) 2 ^ 2 = coord 229 0 by decide]

theorem ramified_unique (I : Ideal O229) [I.IsPrime]
    (h : integerEquiv (coord 229 0) ∈ I) : I = mappedIdeal (P 229 115) := by
  have hpow : (integerEquiv (coord (-1) 2))^2 ∈ I := by
    rw [← map_pow, show coord (-1) 2 ^ 2 = coord 229 0 by decide]
    exact h
  have hle : mappedIdeal (P 229 115) ≤ I := by
    rw [ramified_principal, mappedIdeal_span, Ideal.span_singleton_le_iff_mem]
    exact (inferInstance : I.IsPrime).mem_of_pow_mem 2 hpow
  have hm := ramified_prime.isMaximal (mappedP_ne_zero 229 115 (by decide))
  exact (hm.eq_of_le (inferInstance : I.IsPrime).ne_top hle).symm

theorem class229 : primeClass229 229 115 (by decide) = 1 := by
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  rw [ramified_principal]
  exact mappedIdeal_principal _ inferInstance

theorem value229 : characterValue229 (primeClass229 229 115 (by decide)) = 1 := by
  rw [class229, map_one]

/-- The Euler denominator at a split rational prime, including both
conjugate local factors. The expression is independent of orientation. -/
noncomputable def splitDenominator229 (c : ClassGroup O229) (X : ℂ) : ℂ :=
  (1-characterValue229 c*X)*(1-characterValue229 c⁻¹*X)

theorem split_orientation (c : ClassGroup O229) (X : ℂ) :
    splitDenominator229 c⁻¹ X = splitDenominator229 c X := by
  simp [splitDenominator229, mul_comm]

theorem split_principal (X : ℂ) :
    splitDenominator229 1 X = LocalType.split.artin X := by
  simp [splitDenominator229, LocalType.artin, pow_two]

theorem split_nonprincipal (c : ClassGroup O229) (hc : c ≠ 1) (X : ℂ) :
    splitDenominator229 c X = LocalType.threeCycle.artin X := by
  let a := characterValue229 c
  let b := characterValue229 c⁻¹
  have hab : a*b = 1 := value_inv_product c
  have ha3 : a^3 = 1 := value_cube c
  have ha : a ≠ 1 := fun h => hc ((value_eq_one_iff c).mp h)
  have hs : a^2+a+1 = 0 := by
    have h : (a-1)*(a^2+a+1) = 0 := by linear_combination ha3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha)
  have hb : b = a^2 := by
    calc
      b = a^3*b := by rw [ha3, one_mul]
      _ = a^2*(a*b) := by ring
      _ = a^2 := by rw [hab, mul_one]
  change (1-a*X)*(1-b*X) = 1+X+X^2
  rw [hb] at hab ⊢
  linear_combination X^2 * hab - X * hs

theorem at_two_class (X : ℂ) :
    1-characterValue229 (idealClass (mappedIdeal (Ideal.span {coord 2 0})) inert_two_ne_zero)*X^2 =
      CubicField.euler CubicField.p₂ X := by
  rw [inert_two_class, map_one, one_mul, actual_at_two]
  rfl

theorem at_three_class (X : ℂ) :
    splitDenominator229 (primeClass229 3 1 (by decide)) X = CubicField.euler CubicField.p₃ X := by
  rw [class31, actual_at_three]
  apply split_nonprincipal
  intro h
  exact character_nontrivial (h ▸ map_one characterValue229)

theorem at_229_class (X : ℂ) :
    1-characterValue229 (primeClass229 229 115 (by decide))*X =
      CubicField.euler CubicField.bad X := by
  rw [value229, one_mul, actual_at_229]
  rfl

/-- The two eigenlines interchanged by a transposition give an explicit
basis change for the standard representation. This is the local induced
character calculation; it does not assert an arithmetic reciprocity map. -/
noncomputable def characterBasis229 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![zeta229, 1; 1, zeta229]

theorem characterBasis_det : characterBasis229.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  change zeta229*zeta229 - 1*1 ≠ 0
  rw [mul_one, ← pow_two]
  exact sub_ne_zero.mpr (zeta229_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem zeta_sum : zeta229^2 + zeta229 + 1 = 0 := by
  have h : (zeta229 - 1)*(zeta229^2+zeta229+1) = 0 := by
    linear_combination zeta229_primitive.pow_eq_one
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (zeta229_primitive.ne_one (by decide)))

open Frobenius.RankTwo Matrix in
theorem characterBasis_cycle :
    standard three * characterBasis229 =
      characterBasis229 * !![zeta229, 0; 0, zeta229^2] := by
  have h := zeta_sum
  have h3 := zeta229_primitive.pow_eq_one
  rw [at_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [characterBasis229, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination -h | linear_combination -h3

open Frobenius.RankTwo Matrix in
theorem characterBasis_swap :
    standard two * characterBasis229 =
      characterBasis229 * !![0, 1; 1, 0] := by
  rw [at_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [characterBasis229, Matrix.mul_apply, Fin.sum_univ_two]

/-- Rational-prime class data. The inert and ramified labels mean
a principal prime of residue degree two or one, respectively.
The arithmetic assignment of these labels at every prime is not implicit. -/
inductive ClassPlace229 where
  | split (c : ClassGroup O229)
  | inert
  | ramified

namespace ClassPlace229

noncomputable def kind (v : ClassPlace229) : LocalType := by
  classical
  exact match v with
    | .split c => if c = 1 then .split else .threeCycle
    | .inert => .transposition
    | .ramified => .ramified

noncomputable def denominator (v : ClassPlace229) (X : ℂ) : ℂ := match v with
  | .split c => splitDenominator229 c X
  | .inert => 1-X^2
  | .ramified => 1-X

theorem denominator_eq (v : ClassPlace229) (X : ℂ) :
    v.denominator X = v.kind.artin X := by
  classical
  cases v with
  | split c =>
    by_cases h : c = 1
    · subst c
      simpa [kind, denominator] using split_principal X
    · simpa [kind, denominator, h] using split_nonprincipal c h X
  | inert => rfl
  | ramified => rfl

end ClassPlace229

/-- Exact finite product decomposition, allowing every local type including
the rank-one bad factor. No cancellation or nonvanishing is needed. -/
theorem finite_cubic_factor {ι : Type*} (S : Finset ι)
    (t : ι → LocalType) (X : ι → ℂ) :
    (∏ i ∈ S, (t i).cubic (X i)) =
      (∏ i ∈ S, (1-X i)) * (∏ i ∈ S, (t i).artin (X i)) := by
  simp only [LocalType.cubic_factor, Finset.prod_mul_distrib]

theorem finite_regular_factor {ι : Type*} (S : Finset ι)
    (t : ι → LocalType) (X : ι → ℂ) :
    (∏ i ∈ S, (t i).regular (X i)) * (∏ i ∈ S, (1-X i))^2 =
      (∏ i ∈ S, (t i).quadratic (X i)) * (∏ i ∈ S, (t i).cubic (X i))^2 := by
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => LocalType.regular_factor (t i) (X i))

/-- Class agreement means an arithmetic conjugacy statement, not an
assumed polynomial identity. The ramified case explicitly uses 229. -/
def ClassPlace229.agrees (v : ClassPlace229) (p : Nat.Primes) : Prop :=
  match v.kind with
  | .split => p.val ≠ 229 ∧ CubicField.permutation p = 1
  | .transposition => p.val ≠ 229 ∧
      ∃ b : CubicField.S₃, b⁻¹ * CubicField.permutation p * b = Frobenius.RankTwo.two
  | .threeCycle => p.val ≠ 229 ∧
      ∃ b : CubicField.S₃, b⁻¹ * CubicField.permutation p * b = Frobenius.RankTwo.three
  | .ramified => p = CubicField.bad

open Frobenius Matrix in
private theorem euler_of_conjugacy (p : Nat.Primes) (hp : p.val ≠ 229)
    (g : CubicField.S₃) (b : CubicField.S₃)
    (h : b⁻¹ * CubicField.permutation p * b = g) (X : ℂ) :
    CubicField.euler p X = (1-X • RankTwo.standard g : RankTwo.Mat).det := by
  let a : Nat.Primes → CubicField.S₃ := fun _ => b⁻¹
  have hm : CubicField.main.frob p = some (CubicField.permutation p) := ite_eq_right hp
  have hl : (CubicField.main.conjugate a).frob p = some g := by
    simp [Circle.conjugate, hm, a, h]
  rw [(CubicField.at_good p hp).2, ← CubicField.main.conjugate_euler p a X]
  unfold Circle.euler Circle.localMatrix
  rw [hl]
  rfl

open Frobenius Matrix in
theorem class_place_agreement (v : ClassPlace229) (p : Nat.Primes) (h : v.agrees p) (X : ℂ) :
    CubicField.euler p X = v.denominator X := by
  rw [ClassPlace229.denominator_eq]
  unfold ClassPlace229.agrees at h
  cases hk : v.kind <;> simp only [hk] at h
  · obtain ⟨hp, hperm⟩ := h
    rw [euler_of_conjugacy p hp 1 1 (by simpa using hperm), map_one]
    simp [LocalType.artin, det_fin_two, pow_two]
  · obtain ⟨hp, b, hb⟩ := h
    rw [euler_of_conjugacy p hp _ b hb, RankTwo.at_two]
    simp [LocalType.artin, det_fin_two, pow_two]
  · obtain ⟨hp, b, hb⟩ := h
    rw [euler_of_conjugacy p hp _ b hb, RankTwo.at_three]
    simp [LocalType.artin, det_fin_two]
    ring
  · subst p
    exact actual_at_229 X

/-- Conditional local-to-global comparison: the missing arithmetic input
is the agreement of the class-place assignment with actual Frobenius
types at all rational primes. The convergence is then inherited from the
proved cubic product; no new analytic continuation is asserted. -/
theorem class_euler_product (D : Curvy.Descent.Levels) (v : Nat.Primes → ClassPlace229)
    (hFrob : ∀ p, (v p).agrees p)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((v p).denominator ((p.val : ℂ)^(-s)))⁻¹)
      (CubicField.right D s) := by
  simpa only [← class_place_agreement _ _ (hFrob _)] using CubicField.factors D hs

end Curvy.CubicClassGroup
