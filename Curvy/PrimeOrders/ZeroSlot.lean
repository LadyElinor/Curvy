module

public import Curvy.PrimeOrders.SharedReadings

/-! # Second upper reading at zero weight

Subtract the integral bracket before dividing by the kernel generator.
The remaining factor can still contain the bracket of p.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open TrivSqZeroExt WittVector
variable {p : ℕ} [Fact p.Prime] {s : O p} {w : Input p}

def next (s : O p) (w : Input p) := output (inc p s) (slotColumn 1 1 w)
def approx (s : O p) (w : Input p) := φ p 1 w.1 + bracket s * φ p 1 w.2
def B (s : O p) := max 1 ‖D (inc p s)‖

theorem B_one (s : O p) : 1 ≤ B s := le_max_left _ _
theorem B_pos (s : O p) : 0 < B s := zero_lt_one.trans_le (B_one s)
theorem B_pow (s : O p) : B s ≤ B s ^ p :=
  le_self_pow₀ (B_one s) (Fact.out : p.Prime).ne_zero

theorem peak_one (s : O p) : peak (inc p s) 1 = B s := by
  rw [peak,radius,div_one,max_eq_left (bounded s),one_pow];rfl

theorem lower_small (h : lowerZero s 1 w) :
    B s * ‖θ p w.2‖ ≤ 1 := by
  have ht : inc p 1 ≠ 0 := by simp
  have hs : ‖inc p s‖ ≤ ‖inc p 1‖^2 := by simpa using bounded s
  obtain ⟨y,_,he⟩ := lower_factor ht hs h
  simpa only [map_one,norm_one,peak_one,one_pow] using (balance (w:=w) he ht hs).1

theorem next_eq (s : O p) (w : Input p) :
    (next s w).fst = θ p (approx s w) ∧
    (next s w).snd = δ p (approx s w) + D (inc p s) * atSlot 1 p w.2 := by
  have h := clear_scale 1 (t:=(1:O p)) (by simp) s w
  have h₁ : bracket (1:O p) = 1 := by simp [bracket]
  have h₂ : slotScale 1 (1:O p) = 1 := by rw [slotScale,h₁,map_one,map_one]
  rw [h₂,one_mul,h₁,one_pow,one_mul,read_eq,read_eq] at h
  have hd : δ p (bracket s) = -D (inc p s) := by rw [D_inc,neg_neg]
  rw [next,h,approx,fst_add,fst_mul,fst_inl,snd_add,DualNumber.snd_mul,fst_inl,snd_inl,
    zero_mul,add_zero,map_add,map_mul (θ p),map_add,delta_mul,theta_bracket,hd]
  refine ⟨rfl,?_⟩
  simp only [coord_snd]
  change _ = _ + D (inc p s) * θ p (φ p 1 w.2)
  ring

theorem first_pair (h : lowerZero s 1 w) :
    B s ^ p * ‖(next s w).fst‖ ≤ max (‖(p:ℂ_[p])‖*B s ^ p) 1 ∧
    B s ^ p * ‖atSlot 1 p w.2‖ ≤ max (‖(p:ℂ_[p])‖*B s ^ p) 1 := by
  have h₂ := weighted_transport 1 w.2 (B_pos s).le le_rfl (lower_small h)
  rw [pow_one,one_pow] at h₂
  have e := (lower_eq (t:=(1:O p)) (by simp) s w h).1
  rw [joined,map_add,map_mul,map_mul,map_pow,theta_bracket,theta_bracket,map_one,
    one_pow,one_mul] at e
  have hw : ‖θ p w.1‖ ≤ ‖θ p w.2‖ := by
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bounded s)
  have h₁ := weighted_transport 1 w.1 (B_pos s).le le_rfl
    ((mul_le_mul_of_nonneg_left hw (B_pos s).le).trans (lower_small h))
  rw [pow_one,one_pow] at h₁
  refine ⟨?_,h₂⟩
  rw [(next_eq s w).1,approx,map_add,map_mul,theta_bracket]
  change B s ^ p * ‖atSlot 1 p w.1 + inc p s * atSlot 1 p w.2‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (PadicComplex.isNonarchimedean p _ _)
    (pow_nonneg (B_pos s).le p)).trans ?_
  rw [mul_max_of_nonneg _ _ (pow_nonneg (B_pos s).le p)]
  apply max_le
  · exact h₁
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (bounded s)) (pow_nonneg (B_pos s).le p)).trans h₂

theorem xi_first (p : ℕ) [Fact p.Prime] :
    ‖θ p (φ p 1 (ξ p))‖ = ‖(p:ℂ_[p])‖ := by
  change ‖atSlot 1 p (ξ p)‖ = _
  rw [ξ,map_sub,map_natCast,slot_bracket,map_natCast,pow_one,sub_eq_add_neg]
  have h : ‖-((p:ℂ_[p])^p)‖ < ‖(p:ℂ_[p])‖ := by
    rw [norm_neg,norm_pow]
    exact pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr (p_ne p)) (small p) (Fact.out : p.Prime).one_lt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le]

/-- Extract the small part of w₂ before Frobenius. It suffices to
know its size, without choosing roots of an inverse derivative. -/
theorem split_upper (h : lowerZero s 1 w) :
    ∃ V E : W p, approx s w = φ p 1 (ξ p)*V + E ∧
      B s ^ p * ‖θ p E‖ ≤ 1 ∧
      (1 ≤ ‖(p:ℂ_[p])‖*B s ^ p → bracket (p:O p) ∣ E) := by
  obtain ⟨y,he,_⟩ := lower_factor (t:=(1:O p)) (by simp) (by simpa using bounded s) h
  have ho : bracket (1:O p) = 1 := by simp [bracket]
  rw [joined,ho,one_pow,one_mul,one_mul] at he
  let x := fontaineTheta (O p) p w.2
  obtain ⟨z,hz⟩ := (theta_zero (w.2-bracket x)).mp
    (by rw [map_sub,theta_bracket];exact sub_self _)
  let a := bracket s - φ p 1 (bracket s)
  let J := φ p 1 (bracket x)
  have hj : B s ^ p * ‖θ p J‖ ≤ 1 := by
    change B s ^ p * ‖atSlot 1 p (bracket x)‖ ≤ 1
    rw [slot_bracket,pow_one,norm_pow,← mul_pow]
    exact pow_le_one₀ (mul_nonneg (B_pos s).le (norm_nonneg _)) (lower_small h)
  refine ⟨φ p 1 y + a*φ p 1 z, a*J,?_,?_,?_⟩
  · have e := congrArg (φ p 1) (eq_sub_of_add_eq he)
    have f := congrArg (φ p 1) (sub_eq_iff_eq_add.mp hz)
    rw [map_sub,map_mul,map_mul] at e
    rw [map_add,map_mul] at f
    rw [approx,e,f]
    unfold a J
    ring
  · rw [map_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (theta_bound a))
      (pow_nonneg (B_pos s).le _)).trans hj
  · intro hP
    have h₀ := hj.trans hP
    rw [mul_comm ‖(p:ℂ_[p])‖] at h₀
    have hv := (mul_le_mul_iff_right₀ (pow_pos (B_pos s) p)).mp h₀
    refine dvd_mul_of_dvd_right ?_ _
    unfold J at hv ⊢
    rw [bracket,bracket,phi_teich,← map_pow]
    apply map_dvd
    apply tilt_dvd
    rw [untilt_roots,map_natCast]
    rw [bracket,phi_teich,← map_pow,theta_teich] at hv
    exact hv

theorem xi_change (p : ℕ) [Fact p.Prime] :
    bracket (p:O p) ∣ φ p 1 (ξ p) - ξ p := by
  rw [ξ,map_sub,map_natCast,sub_sub_sub_cancel_left,bracket,phi_teich,pow_one]
  exact dvd_sub dvd_rfl (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)

theorem retained {X : W p} (hx : θ p X = 0) (hd : bracket (p:O p) ∣ X) :
    ‖δ p X‖ ≤ ‖(p:ℂ_[p])‖ := by
  obtain ⟨u,rfl⟩ := hd
  rw [map_mul,theta_bracket,map_natCast] at hx
  have h := (mul_eq_zero.mp hx).resolve_left (p_ne p)
  rw [delta_mul,theta_bracket,map_natCast,h,zero_mul,add_zero,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (delta_kernel h)

theorem second_integral (h : lowerZero s 1 w) (hz : (next s w).fst = 0)
    (hP : 1 ≤ ‖(p:ℂ_[p])‖*B s ^ p) :
    ‖(p:ℂ_[p])‖ * B s ^ p * ‖δ p (approx s w)‖ ≤
      max 1 (‖(p:ℂ_[p])‖^2 * B s ^ p) := by
  obtain ⟨V,E,he,hE,hb⟩ := split_upper h
  rw [(next_eq s w).1] at hz
  have h₁ := hz
  rw [he,map_add,map_mul] at h₁
  have hv : ‖(p:ℂ_[p])‖ * B s ^ p * ‖θ p V‖ ≤ 1 := by
    rw [mul_comm _ (B s ^ p),mul_assoc,← xi_first p,← norm_mul,
      eq_neg_of_add_eq_zero_left h₁,norm_neg]
    exact hE
  have h₂ : bracket (p:O p) ∣ approx s w - ξ p*V := by
    rw [he,show φ p 1 (ξ p)*V+E-ξ p*V = (φ p 1 (ξ p)-ξ p)*V+E by ring]
    exact dvd_add (dvd_mul_of_dvd_left (xi_change p) _) (hb hP)
  have h₃ := retained (by rw [map_sub,hz,map_mul,theta_xi,zero_mul,sub_zero]) h₂
  rw [map_sub,delta_mul,theta_xi,delta_xi,zero_mul,zero_add,mul_one] at h₃
  have e := PadicComplex.isNonarchimedean p (δ p (approx s w)-θ p V) (θ p V)
  rw [sub_add_cancel] at e
  have hn := zero_le_one.trans hP
  refine (mul_le_mul_of_nonneg_left (e.trans (max_le_max h₃ le_rfl)) hn).trans ?_
  rw [mul_max_of_nonneg _ _ hn,max_comm]
  exact max_le_max hv (by exact le_of_eq (by ring))

end Curvy.PrimeOrders.LocalX.Periods
end
