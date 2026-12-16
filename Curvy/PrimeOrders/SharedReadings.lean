module

public import Curvy.PrimeOrders.JointKernel
public import Curvy.PrimeOrders.PairCost

/-! # A paired estimate from a common Witt input

Read both layers at the base slot. The first output at a higher slot
is evaluated on that same kernel. The estimate includes zero outputs
and the case of vanishing derivative.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Coefficients TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {s t : O p} {x c d : ℝ}

theorem near_peak (ht : inc p t ≠ 0) (hs : ‖inc p s‖ ≤ ‖inc p t‖^2) :
    peak (inc p s) ‖inc p t‖ = max (‖inc p t‖^2) ‖D (inc p s)‖ := by
  rw [peak,radius,max_eq_left ((div_le_iff₀ (norm_pos_iff.mpr ht)).mpr (by rwa [← sq]))]

theorem balance {w : Input p} {y : W p}
    (he : inc p t ^ 2 * θ p y + D (inc p s)*θ p w.2 = 0)
    (ht : inc p t ≠ 0) (hs : ‖inc p s‖ ≤ ‖inc p t‖^2) :
    let U := peak (inc p s) ‖inc p t‖
    U * ‖θ p w.2‖ ≤ ‖inc p t‖^2 ∧ U * ‖θ p y‖ ≤ ‖D (inc p s)‖ := by
  have e := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg,norm_mul,norm_mul,norm_pow] at e
  have h₁ := mul_le_of_le_one_right (sq_nonneg ‖inc p t‖) (theta_bound y)
  have h₂ := mul_le_of_le_one_right (norm_nonneg (D (inc p s))) (theta_bound w.2)
  rw [near_peak ht hs]
  dsimp only
  rw [max_mul_of_nonneg _ _ (norm_nonneg _),max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact ⟨max_le (mul_le_of_le_one_right (sq_nonneg _) (theta_bound _)) (e.ge.trans h₁),
    max_le (e.le.trans h₂) (mul_le_of_le_one_right (norm_nonneg _) (theta_bound _))⟩

private theorem one_step {q : ℕ} (hq : q ≠ 0) (s : O p) :
    ‖inc p s - inc p s ^ q‖ ≤ ‖inc p s‖ := by
  rw [sub_eq_add_neg]
  refine plus le_rfl ?_
  rw [norm_neg,norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (bounded s) hq

theorem shared_charge (k : ℕ) (ht : inc p t ≠ 0) (hs : ‖inc p s‖ ≤ ‖inc p t‖^2)
    (hc : ‖inc p s‖ ≤ size p c) (hd : ‖D (inc p s)‖ ≤ size p d)
    (hx : ‖inc p t‖ = size p (x/2)) {w : Input p} (hz : lowerZero s t w) :
    let q := p^k
    let U := peak (inc p s) ‖inc p t‖
    let F := (output (inc p s) (slotColumn k t w)).fst
    U^q * ‖inc p t ^ q * F‖ ≤
      charge q ‖(p:ℂ_[p])‖ (size p c) (size p x) (size p d) (size p (min x d)) := by
  obtain ⟨y,he,hb⟩ := lower_factor ht hs hz
  obtain ⟨ha,hy⟩ := balance (w:=w) hb ht hs
  have hr : ‖inc p t‖^2 = size p x := by rw [hx,half_sq]
  have hU : 0 ≤ peak (inc p s) ‖inc p t‖ := (sq_nonneg _).trans (le_max_left _ _)
  have hH : peak (inc p s) ‖inc p t‖ ≤ size p (min x d) := by
    rw [near_peak ht hs,hr,size_min]
    exact max_le_max le_rfl hd
  have h₁ := weighted_transport k w.2 hU hH (ha.trans hr.le)
  have h₂ := weighted_transport k y hU hH (hy.trans hd)
  have hu := pow_nonneg hU (p^k)
  dsimp only
  rw [high_eq k ht he,charge]
  refine (mul_le_mul_of_nonneg_left (PadicComplex.isNonarchimedean p _ _) hu).trans ?_
  rw [mul_max_of_nonneg _ _ hu]
  apply max_le_max
  · rw [norm_mul,mul_left_comm]
    exact mul_le_mul ((one_step (pow_ne_zero k (Fact.out : p.Prime).ne_zero) s).trans hc) h₁
      (mul_nonneg hu (norm_nonneg _)) (Real.exp_pos _).le
  · rw [norm_mul,norm_mul,norm_pow,norm_pow,← pow_mul,mul_comm (p^k),pow_mul,hr,
        mul_left_comm,mul_left_comm _ ‖atSlot k p (ξ p)‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (slot_xi k p) h₂
      (mul_nonneg hu (norm_nonneg _)) (norm_nonneg _)) (pow_nonneg (Real.exp_pos _).le _)

/-- The two lower pivots have product U in norm. With q = p^k the
higher output has weight 1/q, so clear the denominator by raising U
to q. No finite valuation of the first coefficient is needed. -/
theorem shared_pair (k : ℕ) (ht : inc p t ≠ 0) (hxc : x ≤ c)
    (hc : ‖inc p s‖ ≤ size p c) (hd : ‖D (inc p s)‖ ≤ size p d)
    (hx : ‖inc p t‖ = size p (x/2)) {w : Input p} (hz : lowerZero s t w) :
    let q := p^k
    peak (inc p s) ‖inc p t‖ ^ q * ‖(output (inc p s) (slotColumn k t w)).fst‖ ≤
      size p (q * Frequencies.pair q x c d) := by
  have hs := hc.trans (size_anti p hxc)
  rw [← half_sq p x,← hx] at hs
  have h := shared_charge k ht hs hc hd hx hz
  dsimp only at h ⊢
  rw [norm_mul,norm_pow,mul_left_comm,charge_eq (pow_pos (Fact.out : p.Prime).pos _),
    ← hx] at h
  exact (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr ht) _)).mp h

end Curvy.PrimeOrders.LocalX.Periods
end
