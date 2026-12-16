module

public import Curvy.PrimeOrders.FrobeniusSlots

/-! # The norm form of the four terms in the paired test

Work multiplicatively. This avoids taking a logarithm of a vanishing
coefficient or a zero output.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Coefficients
variable {p : ℕ} [Fact p.Prime]

theorem size_add (p : ℕ) (x y : ℝ) : size p (x+y) = size p x * size p y := by
  rw [size,size,size,← Real.exp_add]
  congr 1
  ring

theorem size_one (p : ℕ) [Fact p.Prime] : size p 1 = ‖(p:ℂ_[p])‖ := by
  simpa only [Nat.cast_one,distance,pow_one,norm_p] using size_nat p 1

theorem size_anti (p : ℕ) {x c : ℝ} (h : x ≤ c) : size p c ≤ size p x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.log_natCast_nonneg p))

theorem half_sq (p : ℕ) (x : ℝ) : size p (x/2)^2 = size p x := by
  rw [sq,← size_add,add_halves]

def charge (q : ℕ) (P S R B H : ℝ) :=
  max (S * max (P*H^q) (R^q)) (R^q * (P * max (P*H^q) (B^q)))

open Frequencies in
theorem charge_eq {q : ℕ} (hq : 0 < q) (x c d : ℝ) :
    charge q ‖(p:ℂ_[p])‖ (size p c) (size p x) (size p d) (size p (min x d)) =
      size p (x/2)^q * size p (q * Frequencies.pair q x c d) := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  rw [charge,← size_one,← size_mul_nat,← size_mul_nat,← size_mul_nat,← size_mul_nat,
    ← size_add,← size_min,← size_min,← size_add,← size_add,← size_add,← size_min,← size_add,
    ← paired_formula h]
  congr 1
  unfold upper liftCost
  rw [mul_add, mul_sub, mul_div_cancel₀ _ h.ne']
  have g (a b : ℝ) :
      min (1+q*min x d) (q*b) + a =
      q*min x d+(a+min 1 (q*(b-min x d))) := by
    rw [add_left_comm,← add_assoc,add_min]
    ring_nf
    rw [min_add_add_right]
  rw [← add_sub_assoc,← add_sub_assoc,add_sub_cancel_left]
  conv_rhs => rw [add_min,← g,← g]
  simp only [add_comm,add_assoc]

theorem weighted_transport (k : ℕ) (w : W p) {H U B : ℝ}
    (hU : 0 ≤ U) (hH : U ≤ H) (hB : U*‖θ p w‖ ≤ B) :
    U^(p^k) * ‖atSlot k p w‖ ≤ max (‖(p:ℂ_[p])‖*H^(p^k)) (B^(p^k)) := by
  have hu := pow_nonneg hU (p^k)
  refine (mul_le_mul_of_nonneg_left (transport k w) hu).trans ?_
  rw [mul_max_of_nonneg _ _ hu,← mul_pow,mul_comm _ ‖(p:ℂ_[p])‖]
  exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hH _) (norm_nonneg _))
    (pow_le_pow_left₀ (mul_nonneg hU (norm_nonneg _)) hB _)

end Curvy.PrimeOrders.LocalX.Periods
end
