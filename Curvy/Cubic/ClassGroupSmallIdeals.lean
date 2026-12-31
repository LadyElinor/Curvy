module

public import Curvy.Cubic.ClassGroupIntegralBasis

/-! # Small prime ideals of the maximal quadratic order. -/

@[expose] public section
namespace Curvy.CubicClassGroup
open NumberField
open scoped nonZeroDivisors

abbrev O229 := 𝓞 Field229

noncomputable def mappedIdeal (I : Ideal Order229) : Ideal O229 :=
  I.map integerEquiv.toRingHom

theorem mappedIdeal_ne_zero {I : Ideal Order229} (h : I ≠ 0) :
    mappedIdeal I ≠ 0 := by
  intro he
  exact h ((Ideal.map_eq_bot_iff_of_injective integerEquiv.injective).mp he)

theorem mappedIdeal_mul (I J : Ideal Order229) :
    mappedIdeal (I*J) = mappedIdeal I * mappedIdeal J := Ideal.map_mul _ _ _

theorem mappedIdeal_span (x : Order229) :
    mappedIdeal (Ideal.span {x}) = Ideal.span {integerEquiv x} := by
  simp [mappedIdeal, Ideal.map_span]

theorem mappedIdeal_principal (I : Ideal Order229) (h : I.IsPrincipal) :
    (mappedIdeal I).IsPrincipal := by
  let _ := h
  exact inferInstanceAs (I.map integerEquiv.toRingHom).IsPrincipal

theorem mappedIdeal_nonprincipal (I : Ideal Order229) (h : ¬ I.IsPrincipal) :
    ¬ (mappedIdeal I).IsPrincipal := by
  intro h'
  let _ := h'
  have hh : ((mappedIdeal I).map integerEquiv.symm.toRingHom).IsPrincipal := inferInstance
  have he : (mappedIdeal I).map integerEquiv.symm.toRingHom = I := by
    rw [mappedIdeal, Ideal.map_map]
    have he' : integerEquiv.symm.toRingHom.comp integerEquiv.toRingHom = RingHom.id Order229 := by
      apply RingHom.ext
      intro x
      exact integerEquiv.symm_apply_apply x
    rw [he', Ideal.map_id]
  exact h (he ▸ hh)

theorem mappedNorm (a b : ℤ) :
    Algebra.norm ℤ (integerEquiv (coord a b)) = qnorm a b := by
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_quadraticAlgebra_apply, coord_norm]

theorem mapped_absNorm_span (a b : ℤ) :
    Ideal.absNorm (mappedIdeal (Ideal.span {coord a b})) = (qnorm a b).natAbs := by
  rw [mappedIdeal_span, Ideal.absNorm_span_singleton, mappedNorm]

theorem ideal_eq_of_le_norm {I J : Ideal O229} (h : I ≤ J)
    (hn : I.absNorm = J.absNorm) (hz : J ≠ 0) : I = J := by
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr h
  have hpos : J.absNorm ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using hz
  have he : J.absNorm * L.absNorm = J.absNorm * 1 := by
    rw [← map_mul, ← hL, hn, mul_one]
  have hL' : L.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos) he
  rw [Ideal.absNorm_eq_one_iff] at hL'
  rw [hL,hL',Ideal.mul_top]

/-- The actual quotient of prime cardinality has the indicated root of
the defining polynomial; no assumed splitting data are used. -/
theorem prime_quotient_root (I : Ideal O229) (p : ℕ) (hp : p.Prime)
    (hn : I.absNorm = p) :
    ∃ r : ZMod p, r*r = r+57 ∧
      (∀ n : ℤ, (n : ZMod p) = r → integerEquiv (coord (-n) 1) ∈ I) ∧
      integerEquiv (coord (p : ℤ) 0) ∈ I := by
  have hcard : Nat.card (O229 ⧸ I) = p := by rw [← Ideal.absNorm_eq_natCard, hn]
  let _ : Finite (O229 ⧸ I) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let _ : Fintype (O229 ⧸ I) := Fintype.ofFinite _
  have hc : Fintype.card (O229 ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, hn]
  let e := ZMod.ringEquivOfPrime (R := O229 ⧸ I) hp hc
  let f : Order229 →+* ZMod p := e.symm.toRingHom.comp ((Ideal.Quotient.mk I).comp integerEquiv.toRingHom)
  let r := f (coord 0 1)
  have hr : r*r = r+57 := by
    change f (coord 0 1) * f (coord 0 1) = f (coord 0 1) + 57
    rw [← map_mul, show coord 0 1 * coord 0 1 = coord 0 1 + 57 by decide, map_add, map_ofNat]
  have mem_of_zero (x : Order229) (hx : f x = 0) : integerEquiv x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.symm.injective
    simpa [f] using hx
  refine ⟨r,hr,?_,?_⟩
  · intro n hn'
    apply mem_of_zero
    rw [show coord (-n) 1 = -(n : Order229) + coord 0 1 by
      ext <;> simp [coord], map_add, map_neg, map_intCast]
    change -(n : ZMod p) + r = 0
    rw [hn',neg_add_cancel]
  · apply mem_of_zero
    rw [show coord (p : ℤ) 0 = (p : Order229) by ext <;> simp [coord], map_natCast]
    exact ZMod.natCast_self p

theorem mappedP_le {I : Ideal O229} {p r : ℤ}
    (hp : integerEquiv (coord p 0) ∈ I)
    (hr : integerEquiv (coord (-r) 1) ∈ I) : mappedIdeal (P p r) ≤ I := by
  rw [mappedIdeal, Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

theorem mappedP_ne_zero (p r : ℤ) (hp : p ≠ 0) :
    mappedIdeal (P p r) ≠ 0 := by
  apply mappedIdeal_ne_zero
  intro h
  have hm : coord p 0 ∈ P p r := Ideal.subset_span (by simp)
  rw [h] at hm
  have he : coord p 0 = 0 := by simpa using hm
  exact hp (congrArg QuadraticAlgebra.re he)

theorem mappedP_eq_of_norm (I : Ideal O229) (p r : ℤ) (hp : p ≠ 0)
    (hn : I.absNorm = p.natAbs)
    (hle : mappedIdeal (P p r) ≤ I)
    (hg : Nat.gcd (qnorm p 0).natAbs (qnorm (-r) 1).natAbs = p.natAbs) :
    I = mappedIdeal (P p r) := by
  have h1 := Ideal.absNorm_dvd_norm_of_mem
    (Ideal.mem_map_of_mem integerEquiv.toRingHom (Ideal.subset_span (s := {coord p 0, coord (-r) 1}) (by simp : coord p 0 ∈ _)))
  have h2 := Ideal.absNorm_dvd_norm_of_mem
    (Ideal.mem_map_of_mem integerEquiv.toRingHom (Ideal.subset_span (s := {coord p 0, coord (-r) 1}) (by simp : coord (-r) 1 ∈ _)))
  change ↑(mappedIdeal (P p r)).absNorm ∣ Algebra.norm ℤ (integerEquiv (coord p 0)) at h1
  change ↑(mappedIdeal (P p r)).absNorm ∣ Algebra.norm ℤ (integerEquiv (coord (-r) 1)) at h2
  rw [mappedNorm] at h1 h2
  have hd : (mappedIdeal (P p r)).absNorm ∣ p.natAbs := by
    rw [← hg]
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
  have he := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hn] at he
  have heq := Nat.dvd_antisymm hd he
  exact (ideal_eq_of_le_norm hle (heq.trans hn.symm) (by
    intro hi
    rw [hi, map_zero] at hn
    exact hp (Int.natAbs_eq_zero.mp hn.symm))).symm

theorem small_maximal_ideal (I : Ideal O229) [I.IsMaximal] (hb : I.absNorm ≤ 7) :
    I = mappedIdeal (P 3 0) ∨ I = mappedIdeal (P 3 1) ∨
    I = mappedIdeal (P 5 2) ∨ I = mappedIdeal (P 5 4) ∨
    I = mappedIdeal (Ideal.span {coord 2 0}) := by
  obtain ⟨p,n,hn,hp,hprime,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hp2 := hprime.two_le
  have hpn : p ≤ 7 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ n)
    simp only [pow_one] at h
    omega
  have hn2 : n ≤ 2 := by
    by_contra! hh
    have ha := Nat.pow_le_pow_left hp2 3
    have hc := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 3 ≤ n)
    norm_num at ha
    omega
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | (exfalso; exact (by decide : ¬ Nat.Prime 4) hprime) | (exfalso; exact (by decide : ¬ Nat.Prime 6) hprime) | omega
  have hn_cases : n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl
  · rw [pow_one] at he
    obtain ⟨r,hr,hm,hmem⟩ := prime_quotient_root I p hprime he
    rcases hp_cases with rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : ¬ ∃ r : ZMod 2, r*r = r+57) ⟨r,hr⟩)
    · have hh : r = 0 ∨ r = 1 := by
        exact (by decide : ∀ x : ZMod 3, x*x = x+57 → x=0 ∨ x=1) r hr
      rcases hh with rfl | rfl
      · left
        apply mappedP_eq_of_norm I 3 0 (by decide) he (mappedP_le hmem (hm 0 (by decide)))
        decide
      · right; left
        apply mappedP_eq_of_norm I 3 1 (by decide) he (mappedP_le hmem (hm 1 (by decide)))
        decide
    · have hh : r = 2 ∨ r = 4 := by
        exact (by decide : ∀ x : ZMod 5, x*x = x+57 → x=2 ∨ x=4) r hr
      rcases hh with rfl | rfl
      · right; right; left
        apply mappedP_eq_of_norm I 5 2 (by decide) he (mappedP_le hmem (hm 2 (by decide)))
        decide
      · right; right; right; left
        apply mappedP_eq_of_norm I 5 4 (by decide) he (mappedP_le hmem (hm 4 (by decide)))
        decide
    · exact False.elim ((by decide : ¬ ∃ r : ZMod 7, r*r = r+57) ⟨r,hr⟩)
  · have h2 : p = 2 := by
      rcases hp_cases with rfl | rfl | rfl | rfl <;> norm_num at he <;> omega
    subst p
    right; right; right; right
    have hm : integerEquiv (coord 2 0) ∈ I := by
      convert hp using 1
      rw [show coord 2 0 = (2 : Order229) by decide, map_ofNat]
      rfl
    have hle : mappedIdeal (Ideal.span {coord 2 0}) ≤ I := by
      rw [mappedIdeal_span, Ideal.span_singleton_le_iff_mem]
      exact hm
    apply (ideal_eq_of_le_norm hle _ (by
      intro h
      rw [h, map_zero] at he
      norm_num at he)).symm
    rw [mapped_absNorm_span, he]
    decide

end Curvy.CubicClassGroup
