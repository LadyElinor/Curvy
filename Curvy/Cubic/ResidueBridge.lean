module

public import Curvy.Cubic.ClassCharacter229
public import Mathlib.FieldTheory.Finite.Basic

/-! # Quadratic splitting and the remaining split-prime reciprocity test -/

@[expose] public section
namespace Curvy.CubicClassGroup
open CubicField
noncomputable section

def QuadraticRoot (p : Nat.Primes) := ∃ r : ZMod p.val, r*r = r+57
def CubicRoot (p : Nat.Primes) := ∃ x : ZMod p.val, f x = 0

private theorem in_prime_field {p : ℕ} [Fact p.Prime] {R : Type*} [Field R] [CharP R p]
    (x : R) : (∃ y : ZMod p, ZMod.castHom (dvd_refl p) R y = x) ↔ x^p = x := by
  rw [← RingHom.mem_fieldRange, ZMod.fieldRange_castHom_eq_bot,
    Subfield.mem_bot_iff_pow_eq_self R p]

/-- Prime-field roots are precisely the fixed labels away from the discriminant. -/
theorem cubic_fixed (p : Nat.Primes) (hp : p.val ≠ 229) :
    CubicRoot p ↔ ∃ i, permutation p i = i := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let T := place p.val
  let := T.char
  let := Ideal.Quotient.field T.Q
  let j := ZMod.castHom (dvd_refl p.val) T.Res
  have fixed (i : Fin 3) : permutation p i = i ↔ ∃ y : ZMod p.val, j y = T.values roots i :=
    (T.fixed_iff roots hp T.is_frob i).trans (in_prime_field (T.values roots i)).symm
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (I := T.Q) (j x)
    have he := T.values_factor roots t
    change T.red t = j x at ht
    rw [ht, show f (j x) = 0 by simpa [f,map_ofNat] using congrArg j hx, eq_comm] at he
    simp only [mul_eq_zero, sub_eq_zero] at he
    rcases he with (h|h)|h
    · exact ⟨0,(fixed 0).mpr ⟨x,h⟩⟩
    · exact ⟨1,(fixed 1).mpr ⟨x,h⟩⟩
    · exact ⟨2,(fixed 2).mpr ⟨x,h⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨y,hy⟩ := (fixed i).mp hi
    refine ⟨y,j.injective ?_⟩
    simpa [f,hy,map_ofNat] using T.values_root roots i

private def vand {R : Type*} [CommRing R] (x : Fin 3 → R) :=
  (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)

private theorem perm_vand {R : Type*} [CommRing R] (x : Fin 3 → R) (g : S₃) :
    (vand (x ∘ g) = vand x ∧ (g = 1 ∨ ∀ i, g i ≠ i)) ∨
    (vand (x ∘ g) = -vand x ∧ ∃! i, g i = i) := by
  have cases3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) := by decide
  have h := cases3 (g 0) (g 1) (g 2) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide))
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact .inl ⟨by simp [vand,a,b,c], .inl (by ext i; fin_cases i <;> simp [a,b,c])⟩
  · exact .inl ⟨by simp [vand,a,b,c]; ring, .inr (by intro i; fin_cases i <;> simp [a,b,c])⟩
  · exact .inl ⟨by simp [vand,a,b,c]; ring, .inr (by intro i; fin_cases i <;> simp [a,b,c])⟩
  · exact .inr ⟨by simp [vand,a,b,c]; ring, 0,a,by intro i; fin_cases i <;> simp [a,b,c]⟩
  · exact .inr ⟨by simp [vand,a,b,c]; ring, 1,b,by intro i; fin_cases i <;> simp [a,b,c]⟩
  · exact .inr ⟨by simp [vand,a,b,c]; ring, 2,c,by intro i; fin_cases i <;> simp [a,b,c]⟩

private theorem quadratic_fixed {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2)
    {R : Type*} [Field R] [CharP R p] (v : R) (hv : v^2 = 229) :
    (∃ r : ZMod p, r*r = r+57) ↔ v^p = v := by
  let j := ZMod.castHom (dvd_refl p) R
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two h2
  rw [← in_prime_field]
  constructor
  · rintro ⟨r,hr⟩
    have hd : (2*r-1)^2 = 229 := by linear_combination 4*hr
    have hm : (j (2*r-1))^2 = v^2 := by rw [← map_pow,hd,map_ofNat,hv]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hm with h|h
    · exact ⟨_,h⟩
    · exact ⟨-(2*r-1), by rw [map_neg,h,neg_neg]⟩
  · rintro ⟨y,hy⟩
    have he : y^2 = 229 := j.injective (by rw [map_pow,hy,hv,map_ofNat])
    refine ⟨(y+1)/2,?_⟩
    field_simp
    linear_combination he

theorem residue_cases (p : Nat.Primes) (hp : p.val ≠ 229) :
    (QuadraticRoot p ∧ (permutation p = 1 ∨ ∀ i, permutation p i ≠ i)) ∨
    (¬ QuadraticRoot p ∧ ∃! i, permutation p i = i) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_cases h2 : p.val = 2
  · have e : p = p₂ := Subtype.ext h2
    subst p
    right
    refine ⟨by change ¬ ∃ r : ZMod 2, r*r = r+57; decide, ?_⟩
    obtain ⟨b,hb⟩ := (place 2).at_two roots (place 2).is_frob
    have h (i : Fin 3) : permutation p₂ (b i) = b (swap i) := by
      rw [← hb]
      simp [permutation,p₂]
    refine ⟨b 2,by change permutation p₂ (b 2) = b 2; rw [h]; rfl,?_⟩
    intro i
    obtain ⟨k,rfl⟩ := b.surjective i
    change permutation p₂ (b k) = b k → b k = b 2
    rw [h, b.injective.eq_iff, b.injective.eq_iff]
    fin_cases k <;> decide
  let T := place p.val
  let := T.char
  let := Ideal.Quotient.field T.Q
  let x := T.values roots
  have hd : (vand x)^2 = 229 := by
    simpa only [vand,x,Place.values,map_pow,map_mul,map_sub,map_ofNat] using
      congrArg T.red roots.discriminant
  have hq : QuadraticRoot p ↔ (vand x)^p.val = vand x := quadratic_fixed h2 _ hd
  have ha : vand (x ∘ permutation p) = (vand x)^p.val := by
    have hr (i : Fin 3) : x (permutation p i) = x i ^ p.val := T.frob_action roots T.is_frob i
    simp only [vand,Function.comp_apply,hr,mul_pow,sub_pow_char]
  rcases perm_vand x (permutation p) with ⟨h,g⟩|⟨h,g⟩
  · exact .inl ⟨hq.mpr (ha.symm.trans h),g⟩
  · refine .inr ⟨fun hroot => ?_,g⟩
    have hn : (2 : T.Res) ≠ 0 := by
      exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime T.Res Nat.prime_two h2
    have hv : vand x ≠ 0 := by
      intro hz
      have h229 : (229 : T.Res) ≠ 0 := by
        exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime T.Res prime229 hp
      exact h229 (by rw [← hd,hz]; norm_num)
    exact mul_ne_zero hn hv (by linear_combination (ha.trans (hq.mp hroot)).symm.trans h)

theorem inert_agrees (p : Nat.Primes) (hp : p.val ≠ 229) (hq : ¬ QuadraticRoot p) :
    ClassPlace229.inert.agrees p := by
  obtain ⟨_,h⟩ := (residue_cases p hp).resolve_left fun h => hq h.1
  exact ⟨hp,one_fixed _ h⟩

theorem split_trivial_iff (p : Nat.Primes) (hp : p.val ≠ 229) (hq : QuadraticRoot p) :
    permutation p = 1 ↔ CubicRoot p := by
  rw [cubic_fixed p hp]
  obtain ⟨_,h⟩ := (residue_cases p hp).resolve_right fun h => h.1 hq
  exact ⟨fun e => ⟨0,by rw [e]; rfl⟩,fun ⟨i,hi⟩ => h.resolve_right fun hn => hn i hi⟩

/-- The kernel of evaluation is the actual mapped two-generator ideal.
No gcd hypothesis on a lift of the residue root is required. -/
theorem root_ideal_norm (p : Nat.Primes) (r : ℤ)
    (hr : (r : ZMod p.val)*(r : ZMod p.val) = (r : ZMod p.val)+57) :
    (mappedIdeal (P (p.val : ℤ) r)).absNorm = p.val := by
  let l : Order229 →ₐ[ℤ] ZMod p.val := QuadraticAlgebra.lift ⟨r, by simpa [add_comm] using hr⟩
  let g : O229 →+* ZMod p.val := l.toRingHom.comp integerEquiv.symm.toRingHom
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(n : O229),map_intCast g n⟩
  have he : mappedIdeal (P (p.val : ℤ) r) = RingHom.ker g := by
    apply le_antisymm
    · apply mappedP_le
      · change g (integerEquiv (coord (p.val : ℤ) 0)) = 0
        rw [show coord (p.val : ℤ) 0 = (p.val : Order229) by ext <;> simp [coord],
          map_natCast,map_natCast]
        exact ZMod.natCast_self _
      · change l (integerEquiv.symm (integerEquiv (coord (-r) 1))) = 0
        rw [AlgEquiv.symm_apply_apply]
        simp [l,QuadraticAlgebra.lift,coord]
    · intro y hy
      obtain ⟨⟨a,b⟩,rfl⟩ := integerEquiv.surjective y
      change l (integerEquiv.symm (integerEquiv (coord a b))) = 0 at hy
      rw [AlgEquiv.symm_apply_apply] at hy
      have hd : (p.val : ℤ) ∣ a+b*r := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [l,QuadraticAlgebra.lift,coord,mul_comm] using hy
      obtain ⟨k,hk⟩ := hd
      apply Ideal.mem_map_of_mem
      have hm : coord a b = coord k 0 * coord (p.val : ℤ) 0 + coord b 0 * coord (-r) 1 := by
        ext <;> simp [coord]
        linear_combination hk
      change coord a b ∈ P (p.val : ℤ) r
      rw [hm]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rw [he,Ideal.absNorm_eq_natCard,Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective hs).toEquiv,Nat.card_zmod]

/-- The unresolved split-prime test, stated without a Galois group, Euler
polynomial or chosen Frobenius lift. -/
def SplitReciprocity : Prop :=
  ∀ p : Nat.Primes, p.val ≠ 229 → ∀ r : ZMod p.val, r*r = r+57 →
    ((mappedIdeal (P (p.val : ℤ) (r.val : ℤ))).IsPrincipal ↔ CubicRoot p)

def rootClass (p : Nat.Primes) (r : ZMod p.val) :=
  primeClass229 (p.val : ℤ) (r.val : ℤ) (by exact_mod_cast p.property.ne_zero)

def residuePlace (p : Nat.Primes) : ClassPlace229 := by
  classical
  exact if p.val = 229 then .ramified else
    if h : QuadraticRoot p then .split (rootClass p h.choose) else .inert

theorem split_agreement (p : Nat.Primes) (hp : p.val ≠ 229) (r : ZMod p.val)
    (hr : r*r = r+57) :
    (ClassPlace229.split (rootClass p r)).agrees p ↔
      ((mappedIdeal (P (p.val : ℤ) (r.val : ℤ))).IsPrincipal ↔ CubicRoot p) := by
  classical
  have hc : rootClass p r = 1 ↔ (mappedIdeal (P (p.val : ℤ) (r.val : ℤ))).IsPrincipal :=
    ClassGroup.mk0_eq_one_iff _
  rw [← hc, ← split_trivial_iff p hp ⟨r,hr⟩]
  by_cases he : rootClass p r = 1
  · simp [ClassPlace229.agrees, ClassPlace229.kind,he,hp]
  simp only [ClassPlace229.agrees, ClassPlace229.kind, ite_eq_right he, hp, ne_eq,
    not_false_eq_true, true_and]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨fun h => (he h).elim, fun h => by
      rw [h,mul_one,inv_mul_cancel] at hb
      exact False.elim ((by decide : (1 : S₃) ≠ Frobenius.RankTwo.three) hb)⟩
  · intro h
    have hn : permutation p ≠ 1 := fun e => he (h.mpr e)
    have ht := ((residue_cases p hp).resolve_right (fun t => t.1 ⟨r,hr⟩)).2
    exact no_fixed _ (ht.resolve_left hn)

theorem residue_agreement (h : SplitReciprocity) (p : Nat.Primes) :
    (residuePlace p).agrees p := by
  classical
  unfold residuePlace
  split
  · rename_i hp
    exact (Subtype.ext hp : p = bad)
  · rename_i hp
    split
    · rename_i hq
      exact (split_agreement p hp _ hq.choose_spec).mpr (h p hp _ hq.choose_spec)
    · exact inert_agrees p hp (by assumption)

theorem residue_product (h : SplitReciprocity) (D : Descent.Levels)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((residuePlace p).denominator ((p.val : ℂ)^(-s)))⁻¹)
      (right D s) := class_euler_product D residuePlace (residue_agreement h) hs

def NormPrime (p : Nat.Primes) := ∃ a b : ℤ, (qnorm a b).natAbs = p.val

theorem norm_implies_quadratic (p : Nat.Primes) (h : NormPrime p) : QuadraticRoot p := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨r,hr,_⟩ := prime_quotient_root _ p.val p.property ((mapped_absNorm_span a b).trans hab)
  exact ⟨r,hr⟩

/-- A witness of either norm sign generates one of the two conjugate ideals.
Taking its conjugate if necessary works for either choice of root. -/
theorem principal_iff_norm (p : Nat.Primes) (r : ℤ)
    (hr : (r : ZMod p.val)*(r : ZMod p.val) = (r : ZMod p.val)+57) :
    (mappedIdeal (P (p.val : ℤ) r)).IsPrincipal ↔ NormPrime p := by
  let J := mappedIdeal (P (p.val : ℤ) r)
  have hn : J.absNorm = p.val := root_ideal_norm p r hr
  have hz : J ≠ 0 := mappedP_ne_zero _ _ (by exact_mod_cast p.property.ne_zero)
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff J).mp h
    obtain ⟨⟨a,b⟩,rfl⟩ := integerEquiv.surjective x
    change J = Ideal.span {integerEquiv (coord a b)} at hx
    exact ⟨a,b,by rw [← mapped_absNorm_span,mappedIdeal_span,← hx,hn]⟩
  · rintro ⟨a,b,hab⟩
    have gen (x y : ℤ) (he : (qnorm x y).natAbs = p.val)
        (hm : integerEquiv (coord x y) ∈ J) : J.IsPrincipal := by
      have eq : mappedIdeal (Ideal.span {coord x y}) = J :=
        ideal_eq_of_le_norm (by rw [mappedIdeal_span,Ideal.span_singleton_le_iff_mem]; exact hm)
          ((mapped_absNorm_span x y).trans (he.trans hn.symm)) hz
      rw [← eq]
      exact mappedIdeal_principal _ inferInstance
    have hm : integerEquiv (coord a b) * integerEquiv (coord (-a-b) b) ∈ J := by
      have hd : (p.val : ℤ) ∣ -qnorm a b := by
        apply Int.natAbs_dvd_natAbs.mp
        simp [hab]
      obtain ⟨k,hk⟩ := hd
      have hf : coord a b * coord (-a-b) b = coord k 0 * coord (p.val : ℤ) 0 := by
        unfold qnorm at hk
        ext <;> simp [coord] <;> first | ring1 | linear_combination hk
      rw [← map_mul,hf,map_mul]
      exact Ideal.mul_mem_left J _ (Ideal.mem_map_of_mem integerEquiv.toRingHom
        (Ideal.subset_span (by simp : coord (p.val : ℤ) 0 ∈
          ({coord (p.val : ℤ) 0,coord (-r) 1} : Set Order229))))
    rcases (residue_prime p.property hn).mem_or_mem hm with h|h
    · exact gen a b hab h
    · exact gen (-a-b) b (by rw [norm_flip,hab]) h

/-- Exact unresolved elementary criterion, restricted to the split good primes. -/
def NormReciprocity : Prop :=
  ∀ p : Nat.Primes, p.val ≠ 229 → QuadraticRoot p → (NormPrime p ↔ CubicRoot p)

local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

theorem norm_reduction : SplitReciprocity ↔ NormReciprocity := by
  have eq (p : Nat.Primes) (r : ZMod p.val) (hr : r*r = r+57) :
      (mappedIdeal (P (p.val : ℤ) (r.val : ℤ))).IsPrincipal ↔ NormPrime p :=
    principal_iff_norm p _ (by simpa using hr)
  constructor
  · intro h p hp hq
    obtain ⟨r,hr⟩ := hq
    exact (eq p r hr).symm.trans (h p hp r hr)
  · intro h p hp r hr
    exact (eq p r hr).trans (h p hp ⟨r,hr⟩)

theorem all_places_iff : (∀ p, (residuePlace p).agrees p) ↔ NormReciprocity := by
  classical
  constructor
  · intro h p hp hq
    have ha := h p
    rw [residuePlace,ite_eq_right hp,dite_eq_left hq] at ha
    have ht := (split_agreement p hp _ hq.choose_spec).mp ha
    exact (principal_iff_norm p (hq.choose.val : ℤ) (by simpa using hq.choose_spec)).symm.trans ht
  · exact fun h => residue_agreement (norm_reduction.mpr h)

/-- The inert branch uses the actual principal maximal ideal of norm p². -/
theorem inert_ideal (p : Nat.Primes) (hq : ¬ QuadraticRoot p) :
    let J := mappedIdeal (Ideal.span {coord (p.val : ℤ) 0})
    J.absNorm = p.val^2 ∧ J.IsMaximal ∧ J.IsPrincipal := by
  intro J
  have hJ : J.absNorm = p.val^2 := by
    unfold J
    rw [mapped_absNorm_span]
    simp [qnorm]
  refine ⟨hJ,?_,mappedIdeal_principal _ inferInstance⟩
  have hj : J ≠ ⊤ := by
    intro e
    rw [e,Ideal.absNorm_top] at hJ
    exact (one_lt_pow₀ p.property.one_lt (by decide : (2 : ℕ) ≠ 0)).ne hJ
  obtain ⟨I,hi,hle⟩ := J.exists_le_maximal hj
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hJ] at hd
  obtain ⟨k,hk,hn⟩ := (Nat.dvd_prime_pow p.property).mp hd
  interval_cases k
  · rw [pow_zero,Ideal.absNorm_eq_one_iff] at hn
    exact (hi.ne_top hn).elim
  · rw [pow_one] at hn
    obtain ⟨r,hr,_⟩ := prime_quotient_root I p.val p.property hn
    exact (hq ⟨r,hr⟩).elim
  · have hz : I ≠ 0 := by
      intro he
      rw [he,map_zero] at hn
      exact (pow_ne_zero 2 p.property.ne_zero) hn.symm
    exact (ideal_eq_of_le_norm hle (hJ.trans hn.symm) hz).symm ▸ hi

end
end Curvy.CubicClassGroup
