module

public import Curvy.PrimeOrders.PeriodLift
public import Curvy.PrimeOrders.Coefficients

/-! # Logarithmic coefficients on the completed field

Represent a nonzero coordinate by a quotient of two integral brackets.
Changing compatible roots changes its logarithmic coefficient by at most one.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open WittVector
variable {p : ℕ} [Fact p.Prime]

def val (p : ℕ) [Fact p.Prime] : Tilt p →* ℂ_[p] :=
  (θ p).toMonoidHom.comp (teichmuller p)

theorem val_eq (x : Tilt p) : val p x = inc p x.untilt := theta_teich x

@[simp] theorem val_roots (x : O p) : val p (roots x) = inc p x := theta_bracket x

def logT (a : Tilt p) := -δ p (teichmuller p a) / val p a

@[simp] theorem logT_one : logT (1 : Tilt p) = 0 := by
  rw [logT,map_one,delta_one,neg_zero,zero_div]

theorem logT_mul {a b : Tilt p} (ha : val p a ≠ 0) (hb : val p b ≠ 0) :
    logT (a*b) = logT a + logT b := by
  unfold logT
  rw [map_mul (teichmuller p),map_mul (val p),delta_mul]
  change -(val p a * _ + val p b * _) / _ = _
  field_simp
  ring

theorem logT_error {a b : Tilt p} (h : val p a = val p b) (ha : val p a ≠ 0) :
    ‖logT a - logT b‖ ≤ 1 := by
  obtain ⟨c,hc⟩ := tilt_dvd (x:=a) (y:=b) (by rw [← val_eq,← val_eq,h])
  have hb : val p b ≠ 0 := h ▸ ha
  rw [hc,map_mul] at h
  have hv := mul_left_cancel₀ hb (h.trans (mul_one _).symm)
  have hd := delta_kernel (w:=teichmuller p c - 1) (by rw [map_sub,map_one]; exact sub_eq_zero.mpr hv)
  rw [map_sub,delta_one,sub_zero] at hd
  rw [hc,logT_mul hb (by rw [hv];exact one_ne_zero),add_sub_cancel_left,logT,
    hv,div_one,norm_neg]
  exact hd

open Classical in
def parts (x : ℂ_[p]) : Tilt p × Tilt p :=
  if h : ‖x‖ ≤ 1 then (roots ⟨x,(mem_iff _).mpr h⟩,1)
  else (1,roots ⟨x⁻¹,(mem_iff _).mpr (by rw [norm_inv];exact
    (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le)⟩)

theorem parts_spec {x : ℂ_[p]} (hx : x ≠ 0) :
    val p (parts x).1 = x*val p (parts x).2 ∧ val p (parts x).2 ≠ 0 := by
  unfold parts
  split
  · simp only [val_roots,map_one,mul_one]
    exact ⟨rfl,one_ne_zero⟩
  · simp only [val_roots,map_one]
    exact ⟨(mul_inv_cancel₀ hx).symm,inv_ne_zero hx⟩

def ℓ (x : ℂ_[p]) : ℂ_[p] := logT (parts x).1 - logT (parts x).2
def D (x : ℂ_[p]) : ℂ_[p] := x * ℓ x

theorem log_product {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖ℓ (x*y) - (ℓ x + ℓ y)‖ ≤ 1 := by
  obtain ⟨ex,hb⟩ := parts_spec hx
  obtain ⟨ey,hd⟩ := parts_spec hy
  obtain ⟨ez,hf⟩ := parts_spec (mul_ne_zero hx hy)
  have ha := ex ▸ mul_ne_zero hx hb
  have hc := ey ▸ mul_ne_zero hy hd
  have he := ez ▸ mul_ne_zero (mul_ne_zero hx hy) hf
  have h := logT_error (a:=(parts (x*y)).1*((parts x).2*(parts y).2))
    (b:=(parts (x*y)).2*((parts x).1*(parts y).1))
    (by simp only [map_mul,ex,ey,ez]; ring)
    (by rw [map_mul,map_mul]; exact mul_ne_zero he (mul_ne_zero hb hd))
  rw [logT_mul he (by rw [map_mul];exact mul_ne_zero hb hd),logT_mul hb hd,
    logT_mul hf (by rw [map_mul];exact mul_ne_zero ha hc),logT_mul ha hc] at h
  unfold ℓ
  convert h using 2
  ring

theorem D_inc (x : O p) : D (inc p x) = -δ p (bracket x) := by
  unfold D ℓ parts
  rw [dite_eq_left (bounded x)]
  change inc p x * (logT (roots x) - logT 1) = _
  rw [logT_one,sub_zero,logT,val_roots]
  by_cases h : inc p x = 0
  · obtain rfl := inc_injective (h.trans (map_zero _).symm)
    rw [bracket,roots_zero (untilt_roots (0 : O p)),teichmuller_zero,map_zero,map_zero,
      zero_mul,neg_zero]
  · exact mul_div_cancel₀ _ h

@[simp] theorem D_one (p : ℕ) [Fact p.Prime] : D (1 : ℂ_[p]) = 0 := by
  simpa [bracket] using D_inc (1 : O p)

@[simp] theorem D_p (p : ℕ) [Fact p.Prime] : D (p : ℂ_[p]) = 1 := by
  have h := delta_xi p
  rw [ξ,map_sub,delta_p,zero_sub] at h
  simpa only [map_natCast,h] using D_inc (p : O p)

/-- Every integral Witt input has the required error. -/
theorem integral_error (w : W p) : ‖δ p w + D (θ p w)‖ ≤ 1 := by
  let x := fontaineTheta (O p) p w
  change ‖δ p w + D (inc p x)‖ ≤ 1
  rw [D_inc,← sub_eq_add_neg,← map_sub]
  exact delta_kernel (by rw [map_sub,theta_bracket];exact sub_self _)

theorem sum_error {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖D (x+y) - (D x + D y)‖ ≤ 1 := by
  let a : O p := ⟨x,(mem_iff _).mpr hx⟩
  let b : O p := ⟨y,(mem_iff _).mpr hy⟩
  have h := integral_error (bracket a + bracket b)
  rw [map_add,map_add,theta_bracket,theta_bracket] at h
  change ‖D (inc p a + inc p b) - (D (inc p a) + D (inc p b))‖ ≤ 1
  rw [D_inc a,D_inc b]
  convert h using 2
  ring

/-- The algebraic coefficient interface used in the flag calculations. -/
def coeffs (p : ℕ) [Fact p.Prime] : Coefficients p where
  L x := ℓ (x : ℂ_[p])
  prime := by rw [PadicComplex.coe_natCast];exact D_p p
  product x y hx hy := by
    simp only [PadicComplex.coe_eq,map_mul]
    exact log_product ((map_ne_zero _).mpr hx)
      ((map_ne_zero _).mpr hy)
  sum x y hx hy := by
    have h := sum_error (x:=(x:ℂ_[p])) (y:=(y:ℂ_[p]))
      (by rwa [PadicComplex.norm_extends]) (by rwa [PadicComplex.norm_extends])
    simp only [PadicComplex.coe_eq,map_add]
    exact h

end Curvy.PrimeOrders.LocalX.Periods
end
