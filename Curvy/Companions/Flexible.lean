module

public import Curvy.Companions.Cost

/-! # Allowing independent inner levels

On the separated family the end-to-end relative gap is (z - 3x)/3.
The residual factors of b, b+3 and b+4 control how small it can be.
-/

@[expose] public section
namespace Curvy.Companions.Cost
open ThreeSites
noncomputable section

lemma third (n : ℕ) :
    (separated n).minima.w = 4^n * layer (middle n + 4) := by
  rw [Chain.minima, layers (separated n).cdSum]
  change layer (1+middle n) * layer 3 * layer (1+middle n+3) = _
  rw [three_layer,mul_one,show 1+middle n+3 = middle n+4 by omega,add_comm 1,
    middle_eq,dyadic_layer]

lemma fourth (n : ℕ) :
    (separated n).minima.t = layer (middle n + 3) * layer (middle n + 4) := by
  rw [Chain.minima, layers (separated n).aeSum]
  change layer 1 * layer (middle n+3) * layer (1+(middle n+3)) = _
  rw [unit_layer,one_mul,show 1+(middle n+3) = middle n+4 by omega]

def exposure (n : ℕ) := layer (middle n) * layer (middle n + 3) * layer (middle n + 4)

lemma exposure_pos (n : ℕ) : 0 < exposure n :=
  Nat.mul_pos (Nat.mul_pos (layer_pos (middle_pos n)) (layer_pos (by omega))) (layer_pos (by omega))

/-- The difference of the outer-left and inner-right determinants is z - 3x. -/
lemma span_eq {n x y z r : ℕ} {m : Profile} (h : (separated n).realizes m x y z) :
    m.w = m.v + r ↔ z = 3*x+r := by
  have hv := h.2.1
  have hw := h.2.2.1
  change middle n*z = 3*y+m.v at hv
  change (1+middle n)*z = 3*(x+y)+m.w at hw
  constructor <;> intro e <;> linarith only [hv,hw,e]

def attainable (n r : ℕ) : Prop :=
  ∃ m : Profile, m.positive ∧ (separated n).feasible m ∧ m.w = m.v + r

lemma four_even {n : ℕ} (hn : 0 < n) : 2 ∣ 4^n :=
  dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 hn.ne')

lemma half_factor {n : ℕ} (hn : 0 < n) : layer (middle n+3) ∣ 4^n + 1 := by
  have he : middle n+3 = 2*(4^n + 1) := by have := middle_eq n; omega
  have ho : Nat.Coprime 2 (4^n + 1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by have := four_even hn; omega)
  have h2 : layer 2 = 1 := by simpa using dyadic_layer 0
  rw [he,layer_mul (by decide) (by positivity) ho,h2,one_mul]
  exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd _)

/-- All three factors constrain an attainable span. The witness h is
the first determinant divided by 4^n. -/
theorem restrictions {n r : ℕ} (hn : 0 < n) (h : attainable n r) :
    ∃ a : ℕ, 0 < a ∧ a < r ∧ 3*a < 2*r ∧
      layer (middle n) ∣ a ∧ layer (middle n + 3) ∣ r-a ∧
      layer (middle n + 4) ∣ 2*r-3*a := by
  obtain ⟨m,hm,hf,hr⟩ := h
  obtain ⟨g,ad,_⟩ := (Chain.primitive_spectrum hm).mp hf
  change (separated n).minima.u ∣ m.u ∧ (separated n).minima.v ∣ m.v ∧
    (separated n).minima.w ∣ m.w ∧ (separated n).minima.t ∣ m.t at ad
  rw [first,third,fourth] at ad
  obtain ⟨⟨i,hi⟩,_,hw,ht⟩ := ad
  let a := layer (middle n)*i
  have hu : m.u = a*4^n := by rw [hi]; unfold a; ring
  have ha : 0 < a := Nat.pos_of_ne_zero fun e => by
    rw [e,zero_mul] at hu
    exact hm.1.ne hu.symm
  have he : m.w + 3*a*4^n = 2*r*4^n := by
    have h1 := g.1
    change middle n*m.w = 3*m.u + (1+middle n)*m.v at h1
    rw [hu,hr] at h1
    rw [hr]
    linarith only [h1,congrArg (fun t => r*t) (middle_eq n)]
  have hq : 0 < (4:ℕ)^n := by positivity
  have hs : 3*a < 2*r := (Nat.mul_lt_mul_right hq).mp
    (by rw [← he]; exact Nat.lt_add_of_pos_left hm.2.2.1)
  have htr : m.t = a*4^n+r := by
    have eq := g.closure
    rw [hr,hu] at eq
    omega
  refine ⟨a,ha,by omega,hs,⟨i,rfl⟩,?_,?_⟩
  · have hd := dvd_trans (dvd_mul_right _ _) ht
    have hh : layer (middle n+3) ∣ a*(4^n+1) := dvd_mul_of_dvd_right (half_factor hn) _
    rw [← Nat.dvd_add_right hh,show a*(4^n+1)+(r-a) = m.t by rw [htr,mul_add,mul_one]; omega]
    exact hd
  · have e : m.w = 4^n*(2*r-3*a) := by
      rw [mul_comm,Nat.sub_mul]; omega
    rw [e] at hw
    exact (Nat.mul_dvd_mul_iff_left hq).mp hw

/-- A constructive choice of determinant levels. -/
def flexible (n : ℕ) : Profile :=
  let H := exposure n
  ⟨H*4^n,H*(4^n-2),H*4^n,H*(4^n+2)⟩

theorem flexible_ok {n : ℕ} (hn : 0 < n) :
    (flexible n).positive ∧ (separated n).feasible (flexible n) := by
  let H := exposure n
  have hp : 0 < H := exposure_pos n
  have he := Nat.le_self_pow hn.ne' 4
  have hv : 0 < 4^n-2 := by omega
  have hpos : (flexible n).positive := by
    change 0 < H*4^n ∧ 0 < H*(4^n-2) ∧ 0 < H*4^n ∧ 0 < H*(4^n+2)
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  refine ⟨hpos,(Chain.primitive_spectrum hpos).mpr ⟨?_,?_,?_⟩⟩
  · change middle n*(H*4^n) = 3*(H*4^n) + (1+middle n)*(H*(4^n-2)) ∧
      middle n*(H*(4^n+2)) = (middle n+3)*(H*4^n) + 1*(H*(4^n-2))
    have h1 := middle_eq n
    have h2 : 4^n-2+2 = 4^n := by omega
    constructor <;> linarith only [congrArg (fun t => H*t) h1,
      congrArg (fun t => H*middle n*t) h2,congrArg (fun t => H*t) h2]
  · change (separated n).minima.u ∣ H*4^n ∧ (separated n).minima.v ∣ H*(4^n-2) ∧
      (separated n).minima.w ∣ H*4^n ∧ (separated n).minima.t ∣ H*(4^n+2)
    rw [first,second,third,fourth]
    unfold H exposure
    exact ⟨⟨layer (middle n+3)*layer (middle n+4),by ring⟩,
      ⟨layer (middle n+4)*(4^n-2),by ring⟩,
      ⟨layer (middle n)*layer (middle n+3),by ring⟩,
      ⟨layer (middle n)*(4^n+2),by ring⟩⟩
  · have := four_even hn
    have ev : 2 ∣ H*4^n := dvd_mul_of_dvd_right this H
    have ev' : 2 ∣ H*(4^n-2) := dvd_mul_of_dvd_right (by omega) H
    have ev'' : 2 ∣ H*(4^n+2) := dvd_mul_of_dvd_right (by omega) H
    change H*4^n%2 = H*(4^n-2)%2 ∧ H*(4^n-2)%2 = H*4^n%2 ∧ H*4^n%2 = H*(4^n+2)%2
    omega

theorem span_upper {n : ℕ} (hn : 0 < n) : attainable n (2*exposure n) := by
  obtain ⟨hp,hf⟩ := flexible_ok hn
  refine ⟨_,hp,hf,?_⟩
  change exposure n * 4^n = exposure n * (4^n-2) + 2 * exposure n
  rw [mul_comm 2,← mul_add,Nat.sub_add_cancel (by have := Nat.le_self_pow hn.ne' 4; omega)]

theorem span_two_iff {n : ℕ} (hn : 0 < n) :
    attainable n 2 ↔ layer (middle n) = 1 ∧ layer (middle n+3) = 1 ∧ layer (middle n+4) = 1 := by
  constructor
  · intro h
    obtain ⟨a,ha,har,_,b,e,f⟩ := restrictions hn h
    rw [show a = 1 by omega] at b e f
    exact ⟨Nat.eq_one_of_dvd_one b,Nat.eq_one_of_dvd_one e,Nat.eq_one_of_dvd_one f⟩
  · rintro ⟨b,e,f⟩
    simpa only [exposure,b,e,f,mul_one] using span_upper hn


/-- A direct test on the two levels for this whole family. -/
theorem levels {n k l : ℕ} (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) :
    (separated n).joins (k*(separated n).minima.u) (l*(separated n).minima.v) ↔
      radical (middle n) * layer (middle n+4) ∣ 3*k + 2*layer (middle n+3)*l ∧ 2 ∣ l := by
  let q := separated n
  let u := k*q.minima.u
  let v := l*q.minima.v
  have mod_eq : q.modulus = radical (middle n) * layer (middle n+4) := by
    change radical (middle n) * layer (1+middle n+3) = _
    rw [show 1+middle n+3 = middle n+4 by omega]
  have a : q.α = 3 := by
    change layer 1 * radical 3 = 3
    rw [unit_layer,one_mul,radical,Nat.prime_three.primeFactors,Finset.prod_singleton]
  have b : q.β = 2 * layer (middle n+3) := by
    change radical (1+middle n) * layer (middle n+3) = _
    rw [add_comm 1,middle_eq]
    have h := layer_factor (2*4^n)
    rw [dyadic_layer] at h
    rw [Nat.mul_right_cancel (by positivity : 0 < (4:ℕ)^n) h]
  have evenU : 2 ∣ u := by
    unfold u q
    rw [first]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (four_even hn) _) _
  have ev : 2 ∣ v ↔ 2 ∣ l := by
    have hb : ¬ 2 ∣ layer (middle n) := fun h => by
      have := dvd_trans h (layer_dvd _)
      have := middle_eq n
      omega
    have he : ¬ 2 ∣ layer (middle n+3) := fun h => by
      have := dvd_trans h (half_factor hn)
      have := four_even hn
      omega
    unfold v q
    rw [second]
    simp only [Nat.prime_two.dvd_mul,hb,he,or_false]
  change q.joins u v ↔ _
  rw [← mod_eq,← b,← a]
  change q.joins (k*q.minima.u) (l*q.minima.v) ↔ _
  rw [Chain.levels_iff hk hl]
  apply and_congr_right
  intro hd
  obtain ⟨d,e⟩ := (q.reduction k l).mpr hd
  obtain ⟨_,h,hw,_⟩ := Chain.complete_data (Nat.mul_pos hk q.minima_pos.1)
    (Nat.mul_pos hl q.minima_pos.2.1) d e
  have evenW : 2 ∣ (q.complete u v).w := by
    apply dvd_trans _ hw
    unfold q
    rw [third]
    exact dvd_mul_of_dvd_left (four_even hn) _
  have cl : u + (q.complete u v).w = v + (q.complete u v).t := h.closure
  change (u%2 = v%2 ∧ v%2 = (q.complete u v).w%2 ∧
    (q.complete u v).w%2 = (q.complete u v).t%2) ↔ 2 ∣ l
  rw [← ev]
  omega

/-- If the three remaining labels are squarefree, the least common
inner multiplier is 2b. The hypothesis is per n. -/
theorem clean_shared {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : attainable n 2) :
    (separated n).joins (k*(separated n).minima.u) (k*(separated n).minima.v) ↔
      2 * middle n ∣ k := by
  obtain ⟨hb,he,hf⟩ := (span_two_iff hn).mp h
  have rb := layer_factor (middle n)
  rw [hb,mul_one] at rb
  have hfour : 4^n % 5 = 1 ∨ 4^n % 5 = 4 := by
    clear hn h hb he hf rb
    induction n with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod _ 4 5]
      rcases ih with e|e <;> rw [e] <;> decide
  have hm := middle_eq n
  have h5 : (middle n).Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm
  have h2 : Nat.Coprime 2 (middle n) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [levels hn hk hk,rb,hf,he,mul_one,mul_one,show 3*k+2*k = 5*k by omega]
  exact ⟨fun g => h2.mul_dvd_of_dvd_of_dvd g.2 (h5.dvd_of_dvd_mul_left g.1),
    fun g => ⟨dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) g) _,
      dvd_trans (dvd_mul_right _ _) g⟩⟩

private lemma prime_layer (p : ℕ) (hp : p.Prime) : layer p = 1 := by
  rw [layer,radical,hp.primeFactors,Finset.prod_singleton,Nat.div_self hp.pos]

/-- The least shared level is 62, yet independent inner levels 1 and 14
give a primitive assignment with end span two. -/
theorem control_31 :
    (∀ k : ℕ, 0 < k → ((separated 2).joins (k*16) k ↔ 62 ∣ k)) ∧
    (separated 2).realizes ⟨16,14,16,18⟩ 1 47 5 ∧
    (separated 2).reuses 1 47 5 ∧ primitive 1 47 5 := by
  have hb : layer (middle 2) = 1 := prime_layer 31 (by decide)
  have he : layer (middle 2+3) = 1 := by
    change layer (2*17) = 1
    rw [layer_mul (by decide) (by decide) (by decide),prime_layer 2 (by decide),
      prime_layer 17 (by decide)]
  have hf : layer (middle 2+4) = 1 := by
    change layer (5*7) = 1
    rw [layer_mul (by decide) (by decide) (by decide),prime_layer 5 (by decide),
      prime_layer 7 (by decide)]
  have r : (separated 2).realizes ⟨16,14,16,18⟩ 1 47 5 := by
    unfold Chain.realizes; decide
  refine ⟨fun k hk => ?_,r,r.reuse_iff.mpr ?_,by unfold primitive; decide⟩
  · have h := clean_shared (by decide : 0 < 2) hk
      ((span_two_iff (by decide : 0 < 2)).mpr ⟨hb,he,hf⟩)
    rw [first,second,hb,he,one_mul,one_mul,mul_one] at h
    exact h
  · change (separated 2).minima.u ∣ 16 ∧ (separated 2).minima.v ∣ 14 ∧
      (separated 2).minima.w ∣ 16 ∧ (separated 2).minima.t ∣ 18
    rw [first,second,third,fourth,hb,he,hf]
    decide

end
end Curvy.Companions.Cost
