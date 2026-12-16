module

public import Curvy.Jet.Spectrum
public import Curvy.Companions.ShiftSieve

/-! # Preserving the three local maxima with one integer shift

A translation in the original direction preserves the determinant.
At any prime of abc exactly one site can forbid a shift residue.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open ThreeSites Finset PrimeOrders.LocalX Periods

variable {p n h j : ℕ}

def offsets (n h p : ℕ) : Finset ℕ :=
  (range p).filter fun r => n / n.gcd h * r ≡ h / n.gcd h [MOD p]

theorem offsets_small (hn : 0 < n) (hp : p.Prime) (h : ℕ) :
    (offsets n h p).card ≤ 1 := by
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left h hn)
  rw [card_le_one]
  intro r hr s hs
  obtain ⟨hr, er⟩ := mem_filter.mp hr
  obtain ⟨hs, es⟩ := mem_filter.mp hs
  have hcop : p.Coprime (n / n.gcd h) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hd' := (er.dvd_iff (dvd_refl p)).mp (dvd_mul_of_dvd_left hd r)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hd'⟩ hc
  exact (Nat.ModEq.cancel_left_of_coprime hcop (er.trans es.symm)).eq_of_lt_of_lt
    (mem_range.mp hr) (mem_range.mp hs)

theorem avoided (hp : p.Prime) (ha : ∀ r ∈ offsets n h p, ¬ p ∣ r+j) :
    ¬ p ∣ h / n.gcd h + n / n.gcd h * j := by
  intro hd
  let r := (p - j%p)%p
  have he : p ∣ r+j := by
    have a := (Nat.mod_modEq (p-j%p) p).add (Nat.mod_modEq j p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt j hp.pos).le] at a
    exact (a.dvd_iff (dvd_refl _)).mpr (dvd_refl p)
  apply ha r _ he
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
  apply Nat.ModEq.add_right_cancel' (n / n.gcd h * j)
  rw [← mul_add]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right he _)).trans
    (Nat.modEq_zero_iff_dvd.mpr hd).symm

/-- Sharpness is required only on the original prime support. -/
def peakValue (n h : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ n →
    ‖(h : ℂ_[p])‖ = max ‖(n : ℂ_[p])‖ ‖D (n : ℂ_[p])‖

theorem shifted_peak (hn : n ≠ 0) (hh : shared n h)
    (ha : ∀ p ∈ n.primeFactors, ∀ r ∈ offsets n h p, ¬ p ∣ r+j) :
    shared n (h+n*j) ∧ peakValue n (h+n*j) := by
  have hm := (shared_iff hn).mp hh
  refine ⟨(shared_iff hn).mpr ?_, ?_⟩
  · rw [add_comm]
    exact Nat.ModEq.modulus_mul_add.trans hm
  intro p hp hd
  have he := avoided hp.out (ha p (Nat.mem_primeFactors.mpr ⟨hp.out,hd,hn⟩))
  have hu : ‖((h / n.gcd h + n / n.gcd h * j : ℕ) : ℂ_[p])‖ = 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends, unit_nat he]
  have eq : h + n*j = n.gcd h * (h / n.gcd h + n / n.gcd h * j) := by
    rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [eq, Nat.cast_mul, norm_mul, hu, mul_one, joint_norm p hn ((matches_iff hn).mpr hm)]

variable (t : Triple) (x y : ℕ)

/-- A prime in the support belongs to exactly one of the three sites. -/
def forbidden (p : ℕ) : Finset ℕ :=
  if p ∣ t.a then offsets t.a x p
  else if p ∣ t.b then offsets t.b y p else offsets t.c (x+y) p

theorem valid : ShiftSieve.valid (forbidden t x y) t.N.primeFactors := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have e : (forbidden t x y p).card ≤ 1 := by
    unfold forbidden
    split
    · exact offsets_small t.ha h _
    split
    · exact offsets_small t.hb h _
    · exact offsets_small t.hc h _
  refine ⟨h, e.trans (by decide), e.trans_lt h.one_lt, ?_⟩
  intro r hr
  unfold forbidden at hr
  split at hr
  · exact mem_range.mp (mem_filter.mp hr).1
  split at hr <;> exact mem_range.mp (mem_filter.mp hr).1

theorem common_shift (hc : compatible t x y) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 9^t.N.primeFactors.card ∧
      compatible t (x+t.a*j) (y+t.b*j) ∧
      peakValue t.a (x+t.a*j) ∧ peakValue t.b (y+t.b*j) ∧
      peakValue t.c (x+t.a*j+(y+t.b*j)) := by
  obtain ⟨j,hj,hle,ha⟩ := ShiftSieve.short _ (valid t x y)
  have ea := shifted_peak (j := j) t.ha.ne' hc.1 (by
    intro p hp
    have h := ha p (Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right t.a t.b) t.c)
      t.hN.ne' hp)
    rwa [forbidden, ite_eq_left (Nat.dvd_of_mem_primeFactors hp)] at h)
  have eb := shifted_peak (j := j) t.hb.ne' hc.2.1 (by
    intro p hp
    have h := ha p (Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left t.b t.a) t.c)
      t.hN.ne' hp)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hna : ¬p ∣ t.a := fun e => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,e,hd⟩ t.cop
    rwa [forbidden, ite_eq_right hna, ite_eq_left hd] at h)
  have ec := shifted_peak (j := j) t.hc.ne' hc.2.2 (by
    intro p hp
    have h := ha p (Nat.primeFactors_mono (dvd_mul_left t.c (t.a*t.b)) t.hN.ne' hp)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hna : ¬p ∣ t.a := fun e => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,e,hd⟩ t.cop_ac
    have hnb : ¬p ∣ t.b := fun e => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,e,hd⟩ t.cop_bc
    rwa [forbidden, ite_eq_right hna, ite_eq_right hnb] at h)
  rw [show x+y+t.c*j = x+t.a*j+(y+t.b*j) by rw [← t.add]; ring] at ec
  exact ⟨j,hj,hle,⟨ea.1,eb.1,ec.1⟩,ea.2,eb.2,ec.2⟩

/-- The fixed first pivot (1,0) and the normalized kernel column attain the actual
Witt maximum. This is a single balanced slot, with both inputs displayed. -/
theorem attained_peak (hn : n ≠ 0) (hh : shared n h) (hm : peakValue n h)
    (p : ℕ) [Fact p.Prime] (hd : p ∣ n) :
    ∃ t : O p, inc p t ^ 2 = (n : ℂ_[p]) ∧
      let T := read p (bracket t)
      ∃ v : Input p, (column T v).2.fst = T.fst⁻¹ ∧
        (output (n : ℂ_[p]) (column T v)).fst = 0 ∧
        (output (n : ℂ_[p]) (column T v)).snd = T.fst⁻¹*h ∧
        IsGreatest (pivots (n : ℂ_[p]) T)
          (‖(output (n : ℂ_[p]) (column T (1,0))).fst‖ *
            ‖(output (n : ℂ_[p]) (column T v)).snd‖) := by
  obtain ⟨t,ht,v,hv,he,hs⟩ := hh p
  refine ⟨t,ht,v,hv,he,hs,?_⟩
  have e : (read p (bracket t)).fst^2 = (n : ℂ_[p]) := by rw [read_bracket, coord_fst, ht]
  have h0 : (read p (bracket t)).fst ≠ 0 := by
    intro ha
    rw [ha, zero_pow (by decide : 2 ≠ 0)] at e
    exact (Nat.cast_ne_zero.mpr hn) e.symm
  have hp := sharp_at_root hn e
  rw [pivot_range (bracket_fit t) h0, hs, norm_mul, norm_inv]
  have hfst : (output (n : ℂ_[p]) (column (read p (bracket t)) (1,0))).fst =
      (read p (bracket t)).fst := by simp [first_eq, column]
  rw [hfst, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul, hm p hd]
  rw [jetMass, dite_eq_left (Fact.out : p.Prime), inv_inv] at hp
  exact hp

def sharpTriple (x y : ℕ) : Prop :=
  compatible t x y ∧ peakValue t.a x ∧ peakValue t.b y ∧ peakValue t.c (x+y)

/-- Requiring all three sites to attain their local maxima leaves the
determinant class unchanged. Only the representative needs a shift. -/
theorem sharp_spectrum {m : ℕ} (hm : 0 < m) :
    (∃ x y, 0 < x ∧ x ≤ t.a * (1 + 9^t.N.primeFactors.card) ∧ 0 < y ∧
      sharpTriple t x y ∧ t.a*y = t.b*x + m) ↔ residue t m := by
  constructor
  · rintro ⟨x,y,_,_,_,h,e⟩
    exact (determinant t e).mp h.1
  intro hr
  obtain ⟨u,v,hu,hua,hv,hc,e⟩ := (spectrum t hm).mpr hr
  obtain ⟨j,_,hj,h⟩ := common_shift t u v hc
  refine ⟨u+t.a*j,v+t.b*j,by omega,?_,by omega,h,?_⟩
  · rw [mul_add, mul_one]
    exact Nat.add_le_add hua (Nat.mul_le_mul_left t.a hj)
  · rw [mul_add, e]
    ring

end Curvy.JetContent
end
