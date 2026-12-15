module

public import Curvy.PrimeOrders.Height

/-! # Avoiding cubes in two consecutive linear forms

For Q ≥ 7 some t in [1,Q²] has both Qt and Qt−1 free of cubes of
primes away from Q. Count the two forbidden residues separately.
An integer telescope avoids a prime number theorem or a density limit.
-/

@[expose] public section
namespace Curvy.PrimeOrders.Sieve
open Finset

private def hits (Q p r : ℕ) :=
  (Icc 1 (Q^2)).filter fun t => (p^3).Coprime Q ∧ Q*t ≡ r [MOD p^3]

private theorem count (Q p r : ℕ) : (hits Q p r).card ≤ Q^2 / p^3 + 1 := by
  rw [← card_range (Q^2 / p^3 + 1)]
  apply card_le_card_of_injOn (fun t => t / p^3)
  · intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp ht).1).2))
  · intro t ht u hu h
    have h₁ := (mem_filter.mp ht).2
    have h₂ := (mem_filter.mp hu).2
    have e : t % p^3 = u % p^3 :=
      Nat.ModEq.cancel_left_of_coprime h₁.1 (h₁.2.trans h₂.2.symm)
    change t / p^3 = u / p^3 at h
    exact (Nat.div_add_mod t (p^3)).symm.trans
      (by rw [e,h,Nat.div_add_mod])

/-- 3 floor(B/p³) fits under the drop in the harmonic quotients. -/
theorem drop (B i : ℕ) :
    3*(B/(i+2)^3) + B/(i+2) ≤ B/(i+1) := by
  have h : 3*(B/(i+2)^3)*(i+1) ≤ B/(i+2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc
      _ = B/(i+2)^3 * (3*(i+1)*(i+2)) := by ring
      _ ≤ B/(i+2)^3 * (i+2)^3 := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (i^3)]
      _ ≤ B := Nat.div_mul_le_self _ _
  rw [Nat.le_div_iff_mul_le (by omega),add_mul]
  exact le_trans (Nat.add_le_add_right h _) (by
    convert Nat.div_mul_le_self B (i+2) using 1
    ring)

private theorem count_sum (Q r j : ℕ) :
    3*(∑ i ∈ range j, (hits Q (i+2) r).card) + Q^2/(j+1) ≤ Q^2 + 3*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,show j.succ + 1 = j+2 by rfl]
    have h := drop (Q^2) j
    have hc := count Q (j+2) r
    omega

private def bad (Q r : ℕ) := (range Q).biUnion fun i => hits Q (i+2) r

private theorem bad_bound (Q r : ℕ) : 3*(bad Q r).card ≤ Q^2 + 3*Q := by
  have h : (bad Q r).card ≤ ∑ i ∈ range Q, (hits Q (i+2) r).card := card_biUnion_le
  exact (Nat.mul_le_mul_left 3 h).trans ((Nat.le_add_right _ _).trans (count_sum Q r Q))

theorem avoid {Q : ℕ} (hq : 7 ≤ Q) :
    ∃ t ∈ Icc 1 (Q^2), ∀ p : ℕ, p.Prime → p.Coprime Q →
      ¬p^3 ∣ Q*t ∧ ¬p^3 ∣ Q*t-1 := by
  have hn : ¬ Icc 1 (Q^2) ⊆ bad Q 0 ∪ bad Q 1 := by
    intro hs
    have he := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Icc] at he
    have : 6*Q < Q^2 := by nlinarith
    have := bad_bound Q 0
    have := bad_bound Q 1
    omega
  obtain ⟨t,ht,ho⟩ := not_subset.mp hn
  refine ⟨t,ht,?_⟩
  intro p hp hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  have h₁ : 7 ≤ Q*t := hq.trans (Nat.le_mul_of_pos_right Q hl)
  have h₂ : Q*t ≤ Q^3 := by simpa [pow_succ',Nat.mul_comm] using Nat.mul_le_mul_left Q hu
  have forbid (r : ℕ) (hr : r = 0 ∨ r = 1) (hd : p^3 ∣ Q*t-r) : False := by
    have h₃ := Nat.le_of_dvd (show 0 < Q*t-r by omega) hd
    have hpq : p ≤ Q := by
      by_contra! he
      have := Nat.pow_lt_pow_left he (by decide : 3 ≠ 0)
      omega
    have hmod : Q*t ≡ r [MOD p^3] := by
      have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_right r
      rwa [Nat.sub_add_cancel (by omega : r ≤ Q*t),zero_add] at he
    have hm : t ∈ bad Q r := by
      have h₄ := hp.two_le
      apply mem_biUnion.mpr
      refine ⟨p-2,mem_range.mpr (by omega),?_⟩
      rw [Nat.sub_add_cancel h₄]
      exact mem_filter.mpr ⟨ht,hc.pow_left 3,hmod⟩
    apply ho
    rcases hr with rfl|rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  exact ⟨forbid 0 (Or.inl rfl), forbid 1 (Or.inr rfl)⟩

end Curvy.PrimeOrders.Sieve
