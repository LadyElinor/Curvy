module

public import Curvy.PrimeWindow.Companion

/-! # Adjacent cells of the factorial split

At N, each divisor j of N delivers one possible LCM jump J(N/j).
The cap m determines which side receives the jump. The products on
the two sides multiply to N even for empty and saturated caps.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset ArithmeticFunction
noncomputable section

def incoming (N m : ℕ) := ∏ j ∈ N.divisors with j ≤ m, jump (N/j)
def outgoing (N m : ℕ) := ∏ j ∈ N.divisors with m < j, jump (N/j)

variable (N m : ℕ)

theorem jump_split (hN : 0 < N) : incoming N m * outgoing N m = N := by
  have h := prod_filter_mul_prod_filter_not N.divisors (fun j => j ≤ m)
    (fun j => jump (N/j))
  simpa only [incoming,outgoing,not_le,Nat.prod_div_divisors,divisor_rows hN] using h

theorem incoming_bounds (hN : 0 < N) : 1 ≤ incoming N m ∧ incoming N m ≤ N := by
  have h : 0 < incoming N m := prod_pos fun _ _ => jump_pos _
  exact ⟨h,Nat.le_of_dvd hN ⟨_,(jump_split N m hN).symm⟩⟩

theorem layers_succ : layers (N+1) m = layers N m * incoming (N+1) m := by
  have he : {j ∈ (N+1).divisors | j ≤ m} = {j ∈ Ioc 0 m | j ∣ N+1} := by
    ext j
    simp only [mem_filter,Nat.mem_divisors,mem_Ioc]
    constructor
    · rintro ⟨⟨hd,hn⟩,hm⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _),hm⟩,hd⟩
    · exact fun h => ⟨⟨h.2,Nat.succ_ne_zero _⟩,h.1.2⟩
  rw [layers,layers,incoming,he,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Nat.succ_div]
  by_cases hd : j ∣ N+1
  · rw [ite_eq_left hd,ite_eq_left hd,mul_comm,jump_lcm]
  · simp [hd]

theorem divisor_succ : divisor (N+1) m = divisor N m * outgoing (N+1) m := by
  apply Nat.mul_right_cancel (layers_pos (N+1) m)
  rw [factorial_split,layers_succ, Nat.factorial_succ]
  calc
    _ = (incoming (N+1) m * outgoing (N+1) m) * (divisor N m * layers N m) := by
        rw [jump_split _ _ (Nat.succ_pos N),factorial_split]
    _ = _ := by ring

theorem incoming_zero : incoming (N+1) 0 = 1 := by
  apply prod_eq_one
  intro j hj
  obtain ⟨hd,hle⟩ := mem_filter.mp hj
  have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos N)
  omega

theorem incoming_full (h : N < m) : incoming (N+1) m = N+1 := by
  have he : outgoing (N+1) m = 1 := by
    apply prod_eq_one
    intro j hj
    obtain ⟨hd,hgt⟩ := mem_filter.mp hj
    have := Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1
    omega
  simpa only [he,mul_one] using jump_split (N+1) m (Nat.succ_pos N)

theorem jump_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : jump (p^k) = p := by
  have he : Real.log (jump (p^k)) = Real.log p := by
    rw [jump_log,vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
  exact_mod_cast Real.log_injOn_pos (by exact_mod_cast jump_pos _ :
    (0:ℝ) < jump (p^k)) (by exact_mod_cast hp.pos : (0:ℝ) < p) he

/-- The exponent can exceed one when several layers change at the same cell. -/
theorem incoming_power {p : ℕ} (hp : p.Prime) (k : ℕ) (hm : 0 < m) :
    incoming (p^k) m = p ^ min k (Nat.log p m + 1) := by
  rw [incoming,prod_filter,Nat.prod_divisors_prime_pow hp,prod_range_succ]
  have h1 : jump 1 = 1 := by simp [jump]
  rw [Nat.pow_div le_rfl hp.pos,Nat.sub_self,pow_zero,h1,ite_self,mul_one]
  calc
    _ = ∏ i ∈ range k with p^i ≤ m, p := by
      rw [prod_filter]
      apply prod_congr rfl
      intro i hi
      have hit := mem_range.mp hi
      rw [Nat.pow_div hit.le hp.pos,jump_power hp (Nat.sub_pos_of_lt hit)]
    _ = _ := by
      have e : {i ∈ range k | p^i ≤ m} = range (min k (Nat.log p m + 1)) := by
        ext i
        simp only [mem_filter,mem_range,lt_min_iff,Nat.lt_succ_iff,
          Nat.le_log_iff_pow_le hp.one_lt hm.ne']
      rw [e,prod_const,card_range]

end
end Curvy.PrimeWindow
