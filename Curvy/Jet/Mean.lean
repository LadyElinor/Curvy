module

public import Curvy.Jet.Integer
public import Mathlib.Data.Nat.Choose.Factorization

/-! # A uniform upper bound for the mean logarithmic arithmetic derivative

Separating 2, 3 and 5 leaves a telescoping estimate over odd integers.
The strict margin below 5/6 is useful in the comparison of three scales.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open Finset

def rate (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) / p

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n :=
  sum_nonneg fun _ _ => by positivity

theorem rate_eq (n : ℕ) : rate n = (slope n : ℝ) / n := by
  rw [rate, slope, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).2.2
  rw [Nat.cast_mul, Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) hp0]
  field_simp

private theorem extend_rate {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    rate n = ∑ p ∈ s, (n.factorization p : ℝ) / p := by
  apply sum_subset hs
  intro p _ hp
  by_cases h : p.Prime
  · have hd : ¬ p ∣ n := fun hd => hp (Nat.mem_primeFactors.mpr ⟨h,hd,hn⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, zero_div]
  · rw [Nat.factorization_eq_zero_of_not_prime n h, Nat.cast_zero, zero_div]

theorem rate_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    rate (m*n) = rate m + rate n := by
  rw [extend_rate hm (subset_union_left (s₂ := n.primeFactors)),
    extend_rate hn (subset_union_right (s₁ := m.primeFactors)), rate,
    Nat.primeFactors_mul hm hn, Nat.factorization_mul hm hn]
  simp only [Finsupp.add_apply, Nat.cast_add, add_div, sum_add_distrib]

theorem rate_prime {p : ℕ} (hp : p.Prime) : rate p = 1 / (p : ℝ) := by
  rw [rate, hp.primeFactors, sum_singleton, hp.factorization_self, Nat.cast_one]

private def weight (p : ℕ) : ℝ := 1 / ((p : ℝ) * (p-1))

private theorem tail_step {p r : ℕ} (hr : 5 ≤ r) (hp : r + 2 ≤ p) :
    1 / (2 * (p : ℝ)) + weight p ≤ 1 / (2 * (r : ℝ)) := by
  have hr' : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℝ) + 2 ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < r := by linarith
  have h1 : (0 : ℝ) < p := by linarith
  have h2 : (0 : ℝ) < p - 1 := by linarith
  unfold weight
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') h2.le]

private theorem tail_sum (s : Finset ℕ) (r : ℕ) (hr : 5 ≤ r)
    (h : ∀ p ∈ s, p.Prime ∧ r+2 ≤ p) : ∑ p ∈ s, weight p ≤ 1 / (2 * (r : ℝ)) := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|hs
    · rw [e, sum_empty]; positivity
    let p := s.min' hs
    have hm : p ∈ s := min'_mem s hs
    obtain ⟨hp,hl⟩ := h p hm
    rw [← sum_erase_add _ _ hm]
    apply le_trans _ (tail_step hr hl)
    refine add_le_add_left (ih (s.erase p) (erase_ssubset hm) p (by omega) ?_) _
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    have hle : p ≤ q := min'_le s q hq'
    obtain ⟨hpr,hq''⟩ := h q hq'
    have := hpr.eq_two_or_odd
    have := hp.eq_two_or_odd
    exact ⟨hpr, by omega⟩

private theorem weight_sum (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, weight p ≤ 49 / 60 := by
  let u := s.filter fun p => 7 ≤ p
  have e : s ⊆ insert 2 (insert 3 (insert 5 u)) := by
    intro p hp
    have pp := h p hp
    by_cases h7 : 7 ≤ p
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hp,h7⟩)))
    have hh : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> first | decide | contradiction
    simp only [mem_insert]
    tauto
  have a : 2 ∉ insert 3 (insert 5 u) := by simp [u]
  have b : 3 ∉ insert 5 u := by simp [u]
  have c : 5 ∉ u := by simp [u]
  have ht := tail_sum u 5 le_rfl (fun p hp => ⟨h p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  apply (sum_le_sum_of_subset_of_nonneg e ?_).trans
  · rw [sum_insert a, sum_insert b, sum_insert c]
    norm_num [weight] at ht ⊢
    linarith
  · intro q hq _
    have hq2 : 2 ≤ q := by
      simp only [mem_insert,u,mem_filter] at hq
      omega
    have he : (1:ℝ) < q := by exact_mod_cast hq2
    unfold weight
    exact one_div_nonneg.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr he.le))

def cumulative (k : ℕ) := rate k.factorial

theorem mean_bound (k : ℕ) : cumulative k ≤ 49 / 60 * k := by
  have h := weight_sum k.factorial.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))
  rw [sum_mul, cumulative, rate]
  apply sum_le_sum
  intro p hp
  have hq := Nat.prime_of_mem_primeFactors hp
  have he : (k.factorial.factorization p : ℝ) ≤ (k : ℝ) / ((p-1 : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hq k)).trans Nat.cast_div_le
  rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one] at he
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg p)).trans_eq ?_
  unfold weight
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cumulative_succ (k : ℕ) :
    cumulative (k+1) = rate (k+1) + cumulative k := by
  rw [cumulative, Nat.factorial_succ, rate_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
  rfl

def oddSum (k : ℕ) : ℝ := ∑ i ∈ range k, rate (2*i+1)

theorem odd_split (k : ℕ) :
    oddSum k = cumulative (2*k) - cumulative k - k/2 := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
    rw [oddSum, sum_range_succ, ← oddSum, ih, mul_add 2 k 1, mul_one,
      show 2*k+2 = (2*k+1)+1 from rfl, cumulative_succ, cumulative_succ (2*k),
      cumulative_succ k, show 2*k+1+1 = 2*(k+1) by ring,
      rate_mul (by decide) (Nat.succ_ne_zero _), rate_prime Nat.prime_two]
    push_cast
    ring

/-- Add the odd contributions at the three scales with equal average weight. -/
def threeSum (k : ℕ) := 9 * oddSum k + 3 * oddSum (3*k) + oddSum (9*k)
def threeTotal (k : ℕ) := 9 * cumulative k + 3 * cumulative (3*k) + cumulative (9*k)

theorem scale_difference (k : ℕ) :
    threeSum k = threeTotal (2*k) - threeTotal k - 27/2 * k := by
  rw [threeSum, odd_split, odd_split, odd_split, threeTotal, threeTotal,
    mul_left_comm 3 2 k, mul_left_comm 9 2 k]
  push_cast
  ring

theorem three_bound (k : ℕ) : threeTotal k ≤ 441/20 * k := by
  have a := mean_bound (3*k)
  have b := mean_bound (9*k)
  push_cast at a b
  unfold threeTotal
  linarith [mean_bound k]

end Curvy.JetContent
end
