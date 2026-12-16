module

public import Curvy.ReturnClasses.ArithmeticSupport
public import Curvy.Companions.Reuse

/-! # Detecting exact orders at a finite resolution

All products use the supplied integer N. The cut at 5 belongs only to
the order-three application. The general detector works also at 2 and 3.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ReturnClasses.Support ThreeSites Finset
noncomputable section

variable {p N m n k : ℕ}

theorem exact_order (hp : p.Prime) (hn : N ≠ 0) :
    depth p (k+1) N = k ↔ N.factorization p = k := by
  rw [depth_eq _ hp hn]
  omega

/-- No smaller cap can distinguish the two orders. -/
theorem collision (hp : p.Prime) (hm : m ≤ k) :
    depth p m (p^k) = depth p m (p^(k+1)) := by
  have h := hp.ne_zero
  simp [depth_eq, hp, h, min_eq_left hm, min_eq_left (show m ≤ k+1 by omega)]

def layer (k N : ℕ) := N.primeFactors.filter fun p => depth p (k+1) N = k

theorem mem_layer (hn : N ≠ 0) :
    p ∈ layer k N ↔ p ∈ N.primeFactors ∧ N.factorization p = k := by
  rw [layer, mem_filter]
  exact and_congr_right fun h => exact_order (Nat.prime_of_mem_primeFactors h) hn

/-- Recover the radical by partition into all positive orders, including 2 and 3 as primes. -/
theorem partition (hn : N ≠ 0) :
    (∏ i ∈ Icc 1 N, ∏ p ∈ layer i N, p) = ThreeSites.radical N := by
  have hd : (↑(Icc 1 N) : Set ℕ).PairwiseDisjoint (fun i => layer i N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hi hj => hij ?_
    exact ((mem_layer hn).mp hi).2.symm.trans ((mem_layer hn).mp hj).2
  have he : (Icc 1 N).biUnion (fun i => layer i N) = N.primeFactors := by
    ext p
    simp only [mem_biUnion, mem_layer hn]
    constructor
    · rintro ⟨_,_,h,_⟩
      exact h
    · intro h
      exact ⟨_, mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd
        hn (Nat.dvd_of_mem_primeFactors h), (Nat.le_mul_of_pos_left _
          (Nat.prime_of_mem_primeFactors h).pos).trans Nat.mul_factorization_le⟩, h, rfl⟩
  unfold ThreeSites.radical
  rw [← he, prod_biUnion hd]

/-- P and σ in the order-three height comparison. -/
def selected (N : ℕ) := (layer 3 N).filter (5 ≤ ·)
def P (N : ℕ) := ∏ p ∈ selected N, p
def σ (N : ℕ) := 3 * L (P N)

theorem selected_eq (hn : N ≠ 0) :
    selected N = N.primeFactors.filter (fun p => 5 ≤ p ∧ N.factorization p = 3) := by
  ext p
  simp only [selected, mem_filter, mem_layer hn]
  tauto

theorem cube_dvd (hn : N ≠ 0) : P N ^ 3 ∣ N := by
  rw [P, selected_eq hn, ← prod_pow]
  refine dvd_trans (b := ∏ p ∈ N.primeFactors.filter (fun p => 5 ≤ p ∧ N.factorization p = 3),
      p ^ N.factorization p) (prod_dvd_prod_of_dvd _ _ ?_) ?_
  · intro p h
    rw [(mem_filter.mp h).2.2]
  · exact (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_pow_factorization hn).symm.dvd

theorem P_pos (hn : N ≠ 0) : 0 < P N := by
  have h := Nat.pos_of_dvd_of_pos (cube_dvd hn) (Nat.pos_of_ne_zero hn)
  by_contra! h'
  simp [Nat.eq_zero_of_le_zero h'] at h

theorem σ_bounds (hn : N ≠ 0) : 0 ≤ σ N ∧ σ N ≤ L N := by
  refine ⟨mul_nonneg (by norm_num) (Real.log_natCast_nonneg _), ?_⟩
  have h := P_pos hn
  have hle := Real.log_le_log (by positivity : (0:ℝ) < ((P N ^ 3 : ℕ) : ℝ))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (cube_dvd hn)))
  simpa [Nat.cast_pow,Real.log_pow,σ,L] using hle

theorem σ_gap (hn : N ≠ 0) : σ N = 0 ∨ 3 * Real.log 5 ≤ σ N := by
  rcases (selected N).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · left
    simp [σ,P,h,L]
  · right
    have h₁ : 5 ≤ P N := (mem_filter.mp hp).2.trans
      (Nat.le_of_dvd (P_pos hn) (dvd_prod_of_mem (fun i => i) hp))
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by exact_mod_cast h₁)) (by norm_num)

theorem witness (hn : N ≠ 0) (hs : 0 < σ N) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ depth p 4 N = 3 ∧ N.factorization p = 3 := by
  rcases (selected N).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [σ,L,P,h] at hs
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := (mem_layer hn).mp h₁
  exact ⟨p, Nat.prime_of_mem_primeFactors h₃, h₂, (mem_filter.mp h₁).2, h₄⟩

private theorem unchanged (hc : m.Coprime n) (h : p ∈ m.primeFactors) :
    (m*n).factorization p = m.factorization p := by
  have hd : ¬ p ∣ n := fun hd => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h,hd⟩) hc
  rw [Nat.factorization_mul_apply_of_coprime hc,
    Nat.factorization_eq_zero_of_not_dvd hd, add_zero]

theorem P_mul (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) :
    P (m*n) = P m * P n := by
  unfold P
  rw [selected_eq (mul_ne_zero hm hn), selected_eq hm, selected_eq hn,
    Nat.primeFactors_mul hm hn, filter_union, prod_union
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hc.disjoint_primeFactors)]
  congr 1
  · exact prod_congr (filter_congr fun p hp => by rw [unchanged hc hp]) (fun _ _ => rfl)
  · exact prod_congr (filter_congr fun p hp => by rw [Nat.mul_comm m, unchanged hc.symm hp])
      (fun _ _ => rfl)

theorem σ_mul (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) :
    σ (m*n) = σ m + σ n := by
  have h := P_pos hm
  have h' := P_pos hn
  simp only [σ,L,P_mul hm hn hc,Nat.cast_mul,Real.log_mul
    (by positivity : (P m : ℝ) ≠ 0) (by positivity : (P n : ℝ) ≠ 0), mul_add]

theorem σ_triple (t : Triple) : σ t.N = σ t.a + σ t.b + σ t.c := by
  rw [Triple.N, σ_mul (mul_ne_zero t.ha.ne' t.hb.ne') t.hc.ne'
    (t.cop_ac.mul_left t.cop_bc), σ_mul t.ha.ne' t.hb.ne' t.cop]

end
end Curvy.PrimeOrders
