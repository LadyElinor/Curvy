module

public import Curvy.PrimeOrders.LocalRoots

/-! # Two first-order error laws

The logarithmic coefficient is allowed to be multiplicative-to-additive
modulo an integral error. For integral sums there is an integral error on
the ordinary coefficient. These laws, motivated by §4, are hypotheses.
This module does not supply a map from a period ring.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX

/-- L is the logarithmic coefficient. Its value at zero is unused.
The normalization at p rules out the identically zero map. -/
structure Coefficients (p : ℕ) [Fact p.Prime] where
  L : PadicAlgCl p → ℂ_[p]
  prime : (p : ℂ_[p]) * L p = 1
  product (x y : PadicAlgCl p) : x ≠ 0 → y ≠ 0 →
    ‖L (x*y) - (L x + L y)‖ ≤ 1
  sum (x y : PadicAlgCl p) : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖((x+y : PadicAlgCl p) : ℂ_[p]) * L (x+y) -
       ((x : ℂ_[p]) * L x + (y : ℂ_[p]) * L y)‖ ≤ 1

namespace Coefficients
variable {p : ℕ} [Fact p.Prime] {d : Coefficients p} {x y : PadicAlgCl p} {R : ℝ}

def D (d : Coefficients p) (x : PadicAlgCl p) := (x : ℂ_[p])*d.L x

theorem norm_D (d : Coefficients p) (x : PadicAlgCl p) :
    ‖d.D x‖ = ‖x‖ * ‖d.L x‖ := by rw [D,norm_mul,PadicComplex.norm_extends]

private theorem add_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x+y‖ ≤ R :=
  (PadicComplex.isNonarchimedean p _ _).trans (max_le hx hy)

private theorem sub_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x-y‖ ≤ R := by
  rw [sub_eq_add_neg]
  exact add_le hx (by rwa [norm_neg])

private theorem transfer {x y : ℂ_[p]} (h : ‖x-y‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x‖ ≤ R := by simpa using add_le h hy

theorem one (d : Coefficients p) : ‖d.L 1‖ ≤ 1 := by
  have h := d.product 1 1 one_ne_zero one_ne_zero
  rwa [one_mul,show d.L 1-(d.L 1+d.L 1) = -d.L 1 by ring,norm_neg] at h

theorem mul (hR : 1 ≤ R) (hx : x ≠ 0) (hy : y ≠ 0)
    (a : ‖d.L x‖ ≤ R) (b : ‖d.L y‖ ≤ R) : ‖d.L (x*y)‖ ≤ R :=
  transfer ((d.product _ _ hx hy).trans hR) (add_le a b)

theorem div (hR : 1 ≤ R) (hx : x ≠ 0) (hy : y ≠ 0)
    (a : ‖d.L x‖ ≤ R) (b : ‖d.L y‖ ≤ R) : ‖d.L (x/y)‖ ≤ R := by
  have h := d.product (x/y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy,norm_sub_rev] at h
  have he := sub_le (transfer (h.trans hR) a) b
  rwa [add_sub_cancel_right] at he

theorem power_error (d : Coefficients p) (hx : x ≠ 0) (k : ℕ) :
    ‖d.L (x^k) - (k:ℂ_[p])*d.L x‖ ≤ 1 := by
  induction k with
  | zero => simpa using d.one
  | succ n ih =>
    have he := add_le (d.product _ _ (pow_ne_zero n hx) hx) ih
    rw [pow_succ,Nat.cast_succ,show d.L (x^n*x)-((n:ℂ_[p])+1)*d.L x =
      d.L (x^n*x)-(d.L (x^n)+d.L x)+(d.L (x^n)-(n:ℂ_[p])*d.L x) by ring]
    exact he

theorem root {k : ℕ} (hR : 1 ≤ R) (hx : x ≠ 0) (hk : ‖(k : PadicAlgCl p)‖ = 1)
    (h : ‖d.L (x^k)‖ ≤ R) : ‖d.L x‖ ≤ R := by
  have e := d.power_error hx k
  rw [norm_sub_rev] at e
  have h' := transfer (e.trans hR) h
  rwa [norm_mul,← PadicComplex.coe_natCast,PadicComplex.norm_extends,hk,one_mul] at h'

theorem minus_one (d : Coefficients p) (hp : 5 ≤ p) : ‖d.L (-1)‖ ≤ 1 := by
  apply root le_rfl (by norm_num) (k:=2) (by simpa using unit_two hp)
  simpa using d.one

/-- Both the coordinate and its first coefficient are controlled.
The bound R need not be one on the unmeasured branches. -/
structure Good (d : Coefficients p) (R : ℝ) (x : PadicAlgCl p) : Prop where
  integral : ‖x‖ ≤ 1
  coeff : ‖d.D x‖ ≤ R

theorem of_log (hx : ‖x‖ ≤ 1) (h : ‖d.L x‖ ≤ R) : d.Good R x :=
  ⟨hx,by rw [norm_D]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans h⟩

theorem Good.log (h : d.Good R x) (hx : ‖x‖ = 1) : ‖d.L x‖ ≤ R := by
  have he := h.coeff
  rwa [norm_D,hx,one_mul] at he

theorem Good.mono (h : d.Good R x) {B : ℝ} (hb : R ≤ B) : d.Good B x :=
  ⟨h.integral,h.coeff.trans hb⟩

theorem zero (d : Coefficients p) (hR : 1 ≤ R) : d.Good R 0 :=
  ⟨by simp,by rw [norm_D,norm_zero,zero_mul]; linarith⟩

theorem unit (d : Coefficients p) (hR : 1 ≤ R) : d.Good R 1 :=
  of_log (norm_one.le) (d.one.trans hR)

theorem Good.add (a : d.Good R x) (b : d.Good R y) (hR : 1 ≤ R) : d.Good R (x+y) :=
  ⟨(PadicAlgCl.isNonarchimedean p x y).trans (max_le a.integral b.integral),
    transfer ((d.sum x y a.integral b.integral).trans hR) (add_le a.coeff b.coeff)⟩

theorem Good.mul (a : d.Good R x) (b : d.Good R y) (hR : 1 ≤ R) : d.Good R (x*y) := by
  by_cases hx : x = 0
  · rw [hx,zero_mul]; exact d.zero hR
  by_cases hy : y = 0
  · rw [hy,mul_zero]; exact d.zero hR
  have hi : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.integral).trans b.integral
  have ht' : ‖x*y‖ * ‖d.L (x*y) - (d.L x+d.L y)‖ ≤ R :=
    (mul_le_of_le_one_left (norm_nonneg _) hi).trans ((d.product _ _ hx hy).trans hR)
  have ha : ‖x*y‖ * ‖d.L x‖ ≤ R := by
    rw [norm_mul,mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) b.integral).trans
      (by rw [← norm_D]; exact a.coeff)
  have hb : ‖x*y‖ * ‖d.L y‖ ≤ R := by
    rw [norm_mul,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) a.integral).trans
      (by rw [← norm_D]; exact b.coeff)
  have he : ∀ z : ℂ_[p], ‖((x*y : PadicAlgCl p) : ℂ_[p])*z‖ = ‖x*y‖*‖z‖ :=
    fun _ => by rw [norm_mul,PadicComplex.norm_extends]
  rw [← he] at ht' ha hb
  rw [mul_sub,mul_add] at ht'
  exact ⟨hi,transfer ht' (add_le ha hb)⟩

theorem Good.neg (a : d.Good R x) (hp : 5 ≤ p) (hR : 1 ≤ R) : d.Good R (-x) := by
  rw [← neg_one_mul]
  exact (of_log (by simp) ((d.minus_one hp).trans hR)).mul a hR

theorem Good.sub (a : d.Good R x) (b : d.Good R y) (hp : 5 ≤ p) (hR : 1 ≤ R) :
    d.Good R (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (b.neg hp hR) hR

theorem Good.div (a : d.Good R x) (b : d.Good R y) (hy : ‖y‖ = 1) (hR : 1 ≤ R) :
    d.Good R (x/y) := by
  have hn := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  rw [div_eq_mul_inv,← one_div]
  exact a.mul (of_log (by rw [one_div,norm_inv,hy,inv_one])
    (Coefficients.div hR one_ne_zero hn ((d.one).trans hR) (b.log hy))) hR

theorem nat (d : Coefficients p) (n : ℕ) : d.Good 1 n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact d.zero le_rfl
  | succ n ih => rw [Nat.cast_succ]; exact ih.add (d.unit le_rfl) le_rfl

theorem integer (d : Coefficients p) {n : ℕ} (hn : n ≠ 0) :
    ‖d.L n‖ ≤ (p:ℝ) := by
  have h : p.Prime := Fact.out
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.one_lt.le
  have hp' : ‖d.L p‖ = (p:ℝ) := by
    have hv := d.norm_D p
    rw [D,PadicComplex.coe_natCast,d.prime,norm_one,← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends,Padic.norm_p,map_natCast] at hv
    rw [← div_eq_inv_mul] at hv
    exact (div_eq_iff (show (p:ℝ) ≠ 0 by positivity)).mp hv.symm |>.trans (one_mul _)
  have ht (k : ℕ) : ‖d.L ((p:PadicAlgCl p)^k)‖ ≤ (p:ℝ) := by
    induction k with
    | zero => rw [pow_zero]; exact d.one.trans hp
    | succ k ih =>
      have hn' : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast h.ne_zero
      rw [pow_succ]
      exact mul hp (pow_ne_zero _ hn') hn' ih hp'.le
  have hu := (d.nat (ordCompl[p] n)).log (unit_nat (Nat.not_dvd_ordCompl h hn))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p,Nat.cast_mul,Nat.cast_pow]
  exact mul hp (pow_ne_zero _ (by exact_mod_cast h.ne_zero))
    (by exact_mod_cast (Nat.ordCompl_pos p hn).ne') (ht _) (hu.trans hp)

/-- If p divides the order, the leading logarithmic coefficient
is integral. This follows directly from the product error law. -/
theorem divisible (d : Coefficients p) {n : ℕ} (hn : n ≠ 0) (he : p ∣ n.factorization p) :
    ‖d.L n‖ ≤ 1 := by
  have h : p.Prime := Fact.out
  have hn' : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast h.ne_zero
  have he' := d.power_error hn' (n.factorization p)
  obtain ⟨k,hk⟩ := he
  have hp : ‖d.L ((p:PadicAlgCl p)^n.factorization p)‖ ≤ 1 := by
    apply transfer he'
    rw [hk,Nat.cast_mul,mul_comm (p:ℂ_[p]),mul_assoc,d.prime,mul_one,
      ← PadicComplex.coe_natCast,PadicComplex.norm_extends]
    exact (d.nat k).integral
  have hu := (d.nat (ordCompl[p] n)).log (unit_nat (Nat.not_dvd_ordCompl h hn))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p,Nat.cast_mul,Nat.cast_pow]
  exact mul le_rfl (pow_ne_zero _ hn') (by exact_mod_cast (Nat.ordCompl_pos p hn).ne') hp hu

end Coefficients
end Curvy.PrimeOrders.LocalX
end
