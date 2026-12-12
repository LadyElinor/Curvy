module

public import Curvy.ExteriorComplex

/-! # The signed primitive returns from the two determinant differentials -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
noncomputable section

variable (D : Levels) (p : Nat.Primes)

def forwardReturn (s : ℂ) (k : ℕ) : ℂ :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  (-↑(Real.log p.val)) * (weight p.val s ^ (k+1) *
    ↑((transfer p.val (D p) ^ (k+1)).trace))

def reverseReturn (s : ℂ) (k : ℕ) : ℂ :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  (↑(Real.log p.val)) * (weight p.val (1-s) ^ (k+1) *
    ↑((transfer p.val (D p) ^ (k+1)).transpose.trace))

theorem forward_value (s : ℂ) (k : ℕ) :
    forwardReturn D p s k = -log (p.val : ℂ) * ((p.val : ℂ)^(-s))^(k+1) := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hn : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have he : Real.sqrt ((p.val : ℝ)^(k+1)) = Real.sqrt p.val ^ (k+1) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hp.le]
  simp only [forwardReturn, transfer_trace, he, one_div, ofReal_inv, ofReal_pow,
    natCast_log, ← inv_pow, ← mul_pow]
  rw [weight, Real.sqrt_eq_rpow, ofReal_cpow hp.le]
  push_cast
  rw [← cpow_neg, ← cpow_add _ _ hn]
  ring_nf

theorem reverse_value (s : ℂ) (k : ℕ) :
    reverseReturn D p s k = -forwardReturn D p (1-s) k := by
  simp only [reverseReturn, forwardReturn, Matrix.trace_transpose, neg_mul, neg_neg]

theorem norm_parameter {s : ℂ} (hs : 0 < s.re) : ‖(p.val : ℂ)^(-s)‖ < 1 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hs)

theorem factor_derivative {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z => forwardFactor D z p)
      (-((p.val : ℂ)^(-s) * log p.val) / (1-(p.val : ℂ)^(-s))^2) s := by
  have hn : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hne : 1 - (p.val : ℂ)^(-s) ≠ 0 := by
    intro h
    have ht := norm_parameter p hs
    rw [← sub_eq_zero.mp h, norm_one] at ht
    exact lt_irrefl _ ht
  simp only [forwardFactor, det_pencil]
  have h := ((((hasDerivAt_id' s).neg.const_cpow (Or.inl hn)).const_sub 1).inv hne)
  simp only [mul_neg_one, neg_neg] at h
  exact h

theorem forward_log {s : ℂ} (hs : 0 < s.re) :
    HasSum (forwardReturn D p s) (logDeriv (fun z => forwardFactor D z p) s) := by
  have hn := norm_parameter p hs
  have hne : 1 - (p.val : ℂ)^(-s) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hn
    exact lt_irrefl _ hn
  have h := ((hasSum_geometric_of_norm_lt_one hn).mul_right ((p.val : ℂ)^(-s))).mul_left
    (-log (p.val : ℂ))
  rw [logDeriv_apply, (factor_derivative D p hs).deriv, funext (forward_value D p s)]
  simp only [pow_succ, forwardFactor, det_pencil] at *
  convert h using 1
  field_simp

theorem reverse_log {s : ℂ} (hs : s.re < 1) :
    HasSum (reverseReturn D p s) (logDeriv (fun z => reverseFactor D z p) s) := by
  have hp : 0 < (1-s).re := by simp; linarith
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  simp only [reverse_factor]
  rw [logDeriv_fun_comp (f := fun z => forwardFactor D z p) (g := fun z => 1-z)
    (factor_derivative D p hp).differentiableAt hd.differentiableAt, hd.deriv,
    mul_neg_one, funext (reverse_value D p s)]
  exact (forward_log D p hp).neg

/-- The left contour is traversed with the opposite sign. Both centered
coefficients now come from the expansions of the determinant factors. -/
theorem centered_returns (g : ℝ → ℝ) (k : ℕ) :
    let t := Contour.time (p,k)
    forwardReturn D p (1/2) k * g t - reverseReturn D p (1/2) k * g (-t) =
      (returnTerm (fun r => D r.1) g (p,k) : ℂ) := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  dsimp only
  simp only [forwardReturn, reverseReturn, returnTerm, weight,
    show (1 : ℂ) - 1/2 = 1/2 by norm_num, sub_self, cpow_zero, one_pow,
    one_mul, ofReal_mul, ofReal_add, ofReal_neg]
  ring

end
end Curvy.Descent
