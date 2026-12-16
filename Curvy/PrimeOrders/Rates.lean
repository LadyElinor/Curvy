module

public import Curvy.PrimeOrders.Orders

/-! # Repeated orders past four

For p ≥ 5 keep the incremental rate on X from §5 of the Beal manuscript.
The rate sum is a numerical function of N. An upper bound for the sum
is a separate arithmetic question. No estimate at 2 or 3 is inferred
from the rates for the other primes.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ThreeSites ReturnClasses.Support Finset
noncomputable section

/-- The part of a companion multiplicity visible past the fourth raw layer. -/
def tail (N : ℕ) := ∑ p ∈ N.primeFactors,
  if 5 ≤ p then ((N.factorization p - 4 : ℕ) : ℝ)*L p else 0

theorem tail_nonneg (N : ℕ) : 0 ≤ tail N := by
  apply sum_nonneg
  intro p _
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  · exact le_rfl

theorem tail_le_repeats (t : Triple) : tail t.N ≤ L t.M := by
  rw [t.repeats_product,L,Nat.cast_prod,Real.log_prod]
  · apply sum_le_sum
    intro p _
    rw [Nat.cast_pow,Real.log_pow]
    have hl := Real.log_natCast_nonneg p
    split
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hl
    · exact mul_nonneg (Nat.cast_nonneg _) hl
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem σ_sum {N : ℕ} (hn : N ≠ 0) :
    σ N = ∑ p ∈ N.primeFactors,
      if 5 ≤ p ∧ N.factorization p = 3 then 3 * L p else 0 := by
  rw [σ,L,P,selected_eq hn,Nat.cast_prod,Real.log_prod,mul_sum,sum_filter]
  · rfl
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

/-- The two increments on the quarters of X add to 0.1162675.
Small primes carry the reference rate before separate corrections. -/
def price (p m : ℕ) : ℝ :=
  if p < 5 then 0.10729*m
  else if m = 3 then 3*0.10009
  else 0.10729*(min m 4 : ℕ) + ((0.30977+0.15530)/4)*((m-4 : ℕ):ℝ)

def bill (N : ℕ) := ∑ p ∈ N.primeFactors, price p (N.factorization p)*L p

theorem price_eq (p m : ℕ) :
    price p m = 0.10729*m - (if 5 ≤ p ∧ m = 3 then 0.00720*3 else 0) +
      (if 5 ≤ p then 0.0089775 * ((m-4 : ℕ):ℝ) else 0) := by
  by_cases h : p < 5
  · simp [price,h,not_le.mpr h]
  have hp := le_of_not_gt h
  by_cases h₃ : m = 3
  · subst m
    norm_num [price,h,hp]
  simp only [price,h,↓reduceIte,h₃,hp,true_and,sub_zero]
  rcases le_total m 4 with hm|hm
  · rw [min_eq_left hm,Nat.sub_eq_zero_of_le hm]
    norm_num
  · rw [min_eq_right hm,Nat.cast_sub hm]
    push_cast
    ring

/-- The cap-four measurement suffices for the order-three correction.
A strictly positive term remains for each exponent above four. -/
theorem bill_eq {N : ℕ} (hn : N ≠ 0) :
    bill N = 0.10729*L N - 0.00720*σ N + 0.0089775*tail N := by
  rw [bill,σ_sum hn,tail,L,Real.log_nat_eq_sum_factorization,
    Finsupp.sum,Nat.support_factorization,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [price_eq]
  unfold L
  split_ifs <;> ring

/-- Once the fourth resolution is filled, all its labels look alike.
The cost still changes by a fixed positive amount per additional order. -/
theorem beyond {p m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 4 ≤ m) :
    depth p 4 (p^m) = depth p 4 (p^(m+1)) ∧
    price p (m+1) - price p m = 0.1162675 := by
  refine ⟨collision hp hm, ?_⟩
  simp only [price,not_lt.mpr h5,show m+1 ≠ 3 by omega,show m ≠ 3 by omega,
    ↓reduceIte,min_eq_right hm,min_eq_right (show 4 ≤ m+1 by omega)]
  rw [Nat.cast_sub hm,Nat.cast_sub (show 4 ≤ m+1 by omega)]
  push_cast
  ring

theorem selected_reuse (t : Triple) : P t.N ^ 2 ∣ t.M := by
  rw [t.repeats_product,P,selected_eq t.hN.ne',← prod_pow]
  refine dvd_trans (b := ∏ p ∈ t.N.primeFactors.filter
    (fun p => 5 ≤ p ∧ t.N.factorization p = 3), p ^ (t.N.factorization p-1))
    (prod_dvd_prod_of_dvd _ _ ?_) (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  intro p hp
  rw [(mem_filter.mp hp).2.2]

end
end Curvy.PrimeOrders
