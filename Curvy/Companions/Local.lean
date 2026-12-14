module

public import Curvy.Companions.Chain
public import Curvy.Companions.ShiftSieve

/-! # The obstruction at two

Each determinant divisible by p forbids one shift residue. Three
divisibilities imply all four by closure. In that case a shift killing
the first pair kills all three coordinates, so there is only one exclusion.
-/

@[expose] public section
namespace Curvy.Companions
open Finset
noncomputable section

def Profile.sameParity (m : Profile) : Prop :=
  m.u % 2 = m.v % 2 ∧ m.v % 2 = m.w % 2 ∧ m.w % 2 = m.t % 2

private lemma ends {x y z : ℕ} (h : primitive x y z) : x ≡ z [MOD 2] := by
  have pair {r s : ℕ} (e : r.Coprime s) : ¬ (2 ∣ r ∧ 2 ∣ s) :=
    fun g => Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,g⟩ e
  obtain ⟨i,j,k,l⟩ := h
  have := pair i
  have := pair j
  have := pair k
  have := pair l
  change x % 2 = z % 2
  omega

namespace Chain
variable {q : Chain} {m : Profile} {x y z : ℕ}

/-- Both the original and companion end coordinates agree modulo two. -/
theorem realizes.parity (h : q.realizes m x y z) (hp : primitive x y z) :
    m.sameParity := by
  have ad := ends (x := q.a) (y := q.b) (z := q.d) ⟨q.ab,q.bd,q.cd,q.ae⟩
  have xz := ends hp
  have e1 : q.a*y ≡ q.d*y [MOD 2] := ad.mul_right _
  have e2 : q.b*x ≡ q.b*z [MOD 2] := xz.mul_left _
  have e3 : q.a*z ≡ q.d*x [MOD 2] := ad.mul xz.symm
  obtain ⟨hu,hv,hw,ht⟩ := h
  rw [add_mul, mul_add] at hw
  rw [mul_add, add_mul] at ht
  unfold Nat.ModEq at e1 e2 e3
  unfold Profile.sameParity
  omega

/-- Four scalar coordinates for the same translation parameter j. -/
def shifts (q : Chain) (m s : Profile) (x y z : ℕ) : Prop :=
  ∀ j : ℕ,
    (x+j*q.a).gcd (y+j*q.b) = (s.u+j).gcd m.u ∧
    (y+j*q.b).gcd (z+j*q.d) = (s.v+j).gcd m.v ∧
    (x+j*q.a+(y+j*q.b)).gcd (z+j*q.d) = (s.w+j).gcd m.w ∧
    (x+j*q.a).gcd (y+j*q.b+(z+j*q.d)) = (s.t+j).gcd m.t

theorem realizes.scalars (h : q.realizes m x y z) (hm : m.positive)
    (hx : 0 < x) (hy : 0 < y) : ∃ s, q.shifts m s x y z := by
  obtain ⟨u,_,hu⟩ := q.abSum.scalar_shift hx hm.1 h.1
  obtain ⟨v,_,hv⟩ := q.bdSum.scalar_shift hy hm.2.1 h.2.1
  obtain ⟨w,_,hw⟩ := q.cdSum.scalar_shift (Nat.add_pos_left hx y) hm.2.2.1 h.2.2.1
  obtain ⟨t,_,ht⟩ := q.aeSum.scalar_shift hx hm.2.2.2 h.2.2.2
  refine ⟨⟨u,v,w,t⟩,fun j => ⟨hu j,hv j,?_,?_⟩⟩
  · rw [show x+j*q.a+(y+j*q.b) = x+y+j*(q.a+q.b) by ring]
    exact hw j
  · rw [show y+j*q.b+(z+j*q.d) = y+z+j*(q.b+q.d) by ring]
    exact ht j

variable {s : Profile}

private lemma common_offset (h : q.realizes m x y z) (hs : q.shifts m s x y z)
    {p : ℕ} (hp : p.Prime) (hu : p ∣ m.u) (hv : p ∣ m.v) (hw : p ∣ m.w) :
    s.u % p = s.v % p ∧ s.u % p = s.w % p ∧ s.u % p = s.t % p := by
  let j := p - s.u % p
  have hj : p ∣ s.u+j := by
    rw [← Nat.modEq_zero_iff_dvd]
    apply ((Nat.mod_modEq s.u p).symm.add_right j).trans
    rw [show s.u%p+j=p by exact Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  obtain ⟨i,k,l,r⟩ := hs j
  have hg := Nat.dvd_gcd hj hu
  rw [← i] at hg
  have hx := dvd_trans hg (Nat.gcd_dvd_left _ _)
  have hy := dvd_trans hg (Nat.gcd_dvd_right _ _)
  have hz : p ∣ z+j*q.d := by
    have eh := h.shift j
    have hb : p ∣ q.b*(z+j*q.d) := by
      rw [eh.2.1]; exact dvd_add (dvd_mul_of_dvd_right hy _) hv
    have hc : p ∣ (q.a+q.b)*(z+j*q.d) := by
      rw [eh.2.2.1]; exact dvd_add (dvd_mul_of_dvd_right (dvd_add hx hy) _) hw
    rcases hp.dvd_mul.mp hb with hb' | e
    · exact (hp.coprime_iff_not_dvd.mpr
        (fun he => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hb',he⟩ q.abSum.cop_bc)
        ).dvd_of_dvd_mul_left hc
    · exact e
  have same {a b v : ℕ} (ha : p ∣ a) (hb : p ∣ b) {n : ℕ}
      (eq : a.gcd b = (v+j).gcd n) : s.u % p = v % p := by
    have hd := Nat.dvd_gcd ha hb
    rw [eq] at hd
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl j)
      ((Nat.modEq_zero_iff_dvd.mpr hj).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_trans hd (Nat.gcd_dvd_left _ _))).symm)
  exact ⟨same hy hz k,same (dvd_add hx hy) hz l,same hx (dvd_add hy hz) r⟩

end Chain

namespace Profile

def offset (p n a : ℕ) : Finset ℕ :=
  if p ∣ n then {a % p} else ∅

def offsets (m s : Profile) (p : ℕ) : Finset ℕ :=
  (offset p m.u s.u ∪ offset p m.v s.v) ∪ (offset p m.w s.w ∪ offset p m.t s.t)

lemma mem_offsets {m s : Profile} {p r : ℕ} :
    r ∈ m.offsets s p ↔
    ((p ∣ m.u ∧ r = s.u % p) ∨ (p ∣ m.v ∧ r = s.v % p)) ∨
    ((p ∣ m.w ∧ r = s.w % p) ∨ (p ∣ m.t ∧ r = s.t % p)) := by
  have test (n a : ℕ) : r ∈ offset p n a ↔ p ∣ n ∧ r = a % p := by
    unfold offset; split <;> simp_all
  simp only [offsets,mem_union,test]

end Profile

namespace Chain
variable {q : Chain} {m s : Profile} {x y z : ℕ}

private lemma offset_bound (h : q.realizes m x y z) (hs : q.shifts m s x y z)
    {p : ℕ} (hp : p.Prime) (hp' : p = 2 → m.sameParity) (hd : p ∣ m.product) :
    (m.offsets s p).card ≤ 2 ∧ (m.offsets s p).card < p := by
  have hc := h.balance.closure
  by_cases hall : p ∣ m.u ∧ p ∣ m.v ∧ p ∣ m.w
  · obtain ⟨hu,hv,hw⟩ := hall
    obtain ⟨eu,ev,ew⟩ := common_offset h hs hp hu hv hw
    have sub : m.offsets s p ⊆ {s.u % p} := by
      intro r hr
      rw [Profile.mem_offsets,← eu,← ev,← ew] at hr
      rw [mem_singleton]; tauto
    have hh := card_le_card sub
    rw [card_singleton] at hh
    have := hp.two_le
    omega
  have hg : 2 < p := by
    by_contra! hn
    have he := le_antisymm hn hp.two_le
    subst p
    have he := hp' rfl
    unfold Profile.sameParity at he
    unfold Profile.product at hd
    simp only [Nat.prime_two.dvd_mul] at hd
    omega
  have e₁ : p ∣ m.u → p ∣ m.w → (p ∣ m.v ↔ p ∣ m.t) := by
    intro u w
    have hu := dvd_add u w
    rw [hc] at hu
    exact ⟨fun v => (Nat.dvd_add_right v).mp hu, fun t => (Nat.dvd_add_left t).mp hu⟩
  have e₂ : p ∣ m.v → p ∣ m.t → (p ∣ m.u ↔ p ∣ m.w) := by
    intro v t
    have hv := dvd_add v t
    rw [← hc] at hv
    exact ⟨fun u => (Nat.dvd_add_right u).mp hv, fun w => (Nat.dvd_add_left w).mp hv⟩
  suffices b : (m.offsets s p).card ≤ 2 from ⟨b,b.trans_lt hg⟩
  have aux (a b : ℕ) : (Profile.offset p a b).card = if p ∣ a then 1 else 0 := by
    unfold Profile.offset; split <;> simp
  unfold Profile.offsets
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
  simp only [aux]
  split_ifs <;> first | decide | tauto

theorem realizes.valid (h : q.realizes m x y z) (hs : q.shifts m s x y z)
    (hp : m.sameParity) :
    ShiftSieve.valid (m.offsets s) m.product.primeFactors := by
  intro p hpm
  have pp := Nat.prime_of_mem_primeFactors hpm
  have g := offset_bound h hs pp (fun _ => hp) (Nat.dvd_of_mem_primeFactors hpm)
  refine ⟨pp,g.1,g.2,?_⟩
  intro r hr
  rw [Profile.mem_offsets] at hr
  rcases hr with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩|⟨_,rfl⟩) <;> exact Nat.mod_lt _ pp.pos

theorem shifts.primitive_of_allowed (hs : q.shifts m s x y z) (hm : m.positive)
    {j : ℕ} (hj : ShiftSieve.allowed (m.offsets s) m.product.primeFactors j) :
    primitive (x+j*q.a) (y+j*q.b) (z+j*q.d) := by
  have cop (n a : ℕ) (hd : n ∣ m.product)
      (ho : ∀ p : ℕ, p ∣ n → a % p ∈ m.offsets s p) : Nat.Coprime (a+j) n := by
    apply Nat.coprime_of_dvd
    intro p pp hv hn
    have hp := Nat.mem_primeFactors.mpr ⟨pp,dvd_trans hn hd,(Profile.product_pos hm).ne'⟩
    exact hj p hp _ (ho p hn) ((((Nat.mod_modEq a p).add_right j).dvd_iff (dvd_refl _)).mpr hv)
  obtain ⟨i,k,l,r⟩ := hs j
  unfold primitive
  simp only [Nat.coprime_iff_gcd_eq_one,i,k,l,r]
  refine ⟨(cop m.u s.u ?_ ?_).gcd_eq_one,(cop m.v s.v ?_ ?_).gcd_eq_one,
    (cop m.w s.w ?_ ?_).gcd_eq_one,(cop m.t s.t ?_ ?_).gcd_eq_one⟩
  all_goals first
    | (unfold Profile.product; solve_by_elim only [dvd_mul_of_dvd_left, dvd_mul_of_dvd_right, dvd_refl])
    | (intro p hd; rw [Profile.mem_offsets]; tauto)

end Chain
end
end Curvy.Companions
