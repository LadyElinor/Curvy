module

public import Curvy.PrimeOrders.Sieve
public import Curvy.PrimeOrders.Total

/-! # Exact addition and exact order three do not by themselves bound height

Take c = 5^k t and b = c-1. A two-residue sieve eliminates every cube
away from five in both b and c. The missed prime 5 has arbitrarily
high order at the last site. These sums lie outside the 3-full domain.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ThreeSites Finset

private theorem blank {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → n.factorization p ≠ 3) : P n = 1 := by
  have he : selected n = ∅ := by
    rw [selected_eq hn.ne']
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hm,_,hv⟩ := mem_filter.mp hp
    exact h p (Nat.prime_of_mem_primeFactors hm) hv
  rw [P,he,prod_empty]

private theorem fifth {n k : ℕ} (hn : 0 < n) (hk : 4 ≤ k) (hd : 5^k ∣ n) :
    ((k:ℝ)-4)*Real.log 5 ≤ tail n := by
  have hp : Nat.Prime 5 := by decide
  have hv := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,(hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega),hn.ne'⟩
  unfold tail
  refine le_trans ?_ (single_le_sum (fun p _ => ?_) hm)
  · simp only [le_refl,↓reduceIte,L,Nat.cast_ofNat]
    rw [Nat.cast_sub (by omega : 4 ≤ n.factorization 5)]
    push_cast
    exact mul_le_mul_of_nonneg_right (by gcongr)
      (Real.log_nonneg (by norm_num))
  · split
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    · exact le_rfl

theorem obstruction {k : ℕ} (hk : 4 ≤ k) :
    ∃ s : Triple, s.a = 1 ∧ 5^k ≤ s.c ∧ s.c ≤ 5^(3*k) ∧ k ≤ s.c.factorization 5 ∧
      P s.N = 1 ∧ ((k:ℝ)-4)*Real.log 5 ≤ tail s.c ∧ ¬ThreeFull s := by
  have h5 : Nat.Prime 5 := by decide
  have hq : 7 ≤ 5^k := le_trans (by norm_num : 7 ≤ 5^4) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨t,ht,avoid⟩ := Sieve.avoid hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  let c := 5^k*t
  let b := c-1
  have hc : 5^k ≤ c := Nat.le_mul_of_pos_right _ hl
  have hcp : 0 < c := by omega
  have hb : 1 < b := by unfold b; omega
  have hb' : 0 < b := by omega
  have hd : 5^k ∣ c := dvd_mul_right _ _
  have hv := (h5.pow_dvd_iff_le_factorization hcp.ne').mp hd
  have hadd : 1+b=c := by unfold b; omega
  have hsmall (p : ℕ) (hp : p.Prime) (he : p ≠ 5) :
      ¬p^3 ∣ c ∧ ¬p^3 ∣ b :=
    avoid p hp (((Nat.coprime_primes hp h5).mpr he).pow_right k)
  have hbfree (p : ℕ) (hp : p.Prime) : ¬p^3 ∣ b := by
    by_cases he : p = 5
    · subst p
      have hdc := (h5.dvd_iff_one_le_factorization hcp.ne').mpr (by omega)
      intro e
      have hdb : 5 ∣ b := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) e
      omega
    · exact (hsmall p hp he).2
  have hbp : P b = 1 := blank hb' fun p hp e =>
    hbfree p hp ((hp.pow_dvd_iff_le_factorization hb'.ne').mpr e.ge)
  have hcpp : P c = 1 := by
    apply blank hcp
    intro p hp e
    by_cases he : p = 5
    · subst p; omega
    · exact (hsmall p hp he).1 ((hp.pow_dvd_iff_le_factorization hcp.ne').mpr e.ge)
  let s : Triple := ⟨1,b,c,by decide,hb',hadd,Nat.coprime_one_left _⟩
  refine ⟨s,rfl,hc,?_,hv,?_,fifth hcp hk hd,?_⟩
  · change 5^k*t ≤ 5^(3*k)
    rw [Nat.mul_comm 3 k, pow_mul, pow_succ']
    exact Nat.mul_le_mul_left _ hu
  · change P (1*b*c) = 1
    rw [one_mul,P_mul hb'.ne' hcp.ne' s.cop_bc,hbp,hcpp,one_mul]
  · intro full
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb.ne'
    exact hbfree p hp ((hp.pow_dvd_iff_le_factorization hb'.ne').mpr
      (full.2.1 p (Nat.mem_primeFactors.mpr ⟨hp,hpb,hb'.ne'⟩)))

/-- Even at fixed P = 1 no finite upper bound works for all primitive sums. -/
theorem unbounded (B : ℕ) :
    ∃ t : Triple, t.a = 1 ∧ P t.N = 1 ∧ B < t.c ∧ ¬ThreeFull t := by
  obtain ⟨s,h₁,hs,_,_,he,_,hf⟩ := obstruction (by omega : 4 ≤ B+4)
  have h₂ := (Nat.lt_two_pow_self : B < 2^B).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 5) B)
  exact ⟨s,h₁,he,h₂.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : B ≤ B+4)).trans hs),hf⟩

theorem tail_mono {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) : tail m ≤ tail n := by
  have hm := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)).ne'
  unfold tail
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hd hn) ?_)
  · apply sum_le_sum
    intro p _
    split
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.sub_le_sub_right ((Nat.factorization_le_iff_dvd hm hn).mpr hd p) 4))
        (Real.log_natCast_nonneg p)
    · exact le_rfl
  · intro p _ _
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    · exact le_rfl

/-- The same construction defeats any bound for the excess that uses only P. -/
theorem unbounded_tail (B : ℝ) :
    ∃ s : Triple, P s.N = 1 ∧ B < tail s.c ∧ B < L s.M ∧ ¬ThreeFull s := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 5)
  obtain ⟨k,hk⟩ := exists_nat_gt (B / Real.log 5)
  obtain ⟨s,_,_,_,_,he,ht,hf⟩ := obstruction (Nat.le_add_left 4 k)
  have h : B < tail s.c := by
    push_cast at ht
    linarith [(div_lt_iff₀ hp).mp hk]
  have hm := tail_mono (dvd_mul_left s.c (s.a*s.b)) s.hN.ne'
  exact ⟨s,he,h,(h.trans_le hm).trans_le (tail_le_repeats s),hf⟩

end Curvy.PrimeOrders
