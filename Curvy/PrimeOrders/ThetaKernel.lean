module

public import Curvy.PrimeOrders.IntegralTilt

/-! # The principal kernel of the integral Fontaine map
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

/-- Successive division modulo a uniform scale, with the remainder
staying in the same ideal at each step. -/
theorem lift_division {A : Type*} [CommRing A] (t q : A)
    [IsAdicComplete (Ideal.span {t}) A] (I : Ideal A)
    (step : ∀ w : I, ∃ b : A, ∃ v : I, (w : A) = q*b+t*v.val)
    (x : A) (hx : x ∈ I) : q ∣ x := by
  choose b v hv using step
  let f : ℕ → I := Nat.rec ⟨x,hx⟩ fun _ w => v w
  let S (n : ℕ) := ∑ i ∈ Finset.range n, t^i * b (f i)
  have eq (n : ℕ) : x = q*S n + t^n*(f n).val := by
    induction n with
    | zero => simp [S,f]
    | succ n ih =>
      have he : (f n).val = q*b (f n) + t*(f (n+1)).val := hv (f n)
      rw [ih,he,show S (n+1) = S n + t^n*b (f n) from Finset.sum_range_succ _ n,pow_succ]
      ring
  have hd {m n : ℕ} (h : m ≤ n) : t^m ∣ S m - S n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold S
    rw [Finset.sum_range_add,sub_add_cancel_left,dvd_neg]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow t (Nat.le_add_right m i)) _
  obtain ⟨L,hL⟩ := IsPrecomplete.prec (I:=Ideal.span {t}) (M:=A) inferInstance (f:=S)
    (fun {_ _} h => by
      simpa only [smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,SModEq.sub_mem,
        Ideal.mem_span_singleton] using hd h)
  refine ⟨L, sub_eq_zero.mp (IsHausdorff.haus (I:=Ideal.span {t}) inferInstance _ ?_)⟩
  intro n
  simp only [smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,SModEq.sub_mem,
    Ideal.mem_span_singleton,sub_zero] at hL ⊢
  rw [eq n,show q*S n+t^n*(f n).val-q*L = q*(S n-L)+t^n*(f n).val by ring]
  exact dvd_add (dvd_mul_of_dvd_right (hL n) _) (dvd_mul_right _ _)

open WittVector
variable {p : ℕ} [Fact p.Prime]

def θ (p : ℕ) [Fact p.Prime] : W p →+* ℂ_[p] :=
  (inc p).comp (fontaineTheta (O p) p)

def bracket (x : O p) : W p := teichmuller p (roots x)

def ξ (p : ℕ) [Fact p.Prime] : W p := p - bracket (p : O p)

@[simp] theorem theta_teich (a : Tilt p) :
    θ p (teichmuller p a) = inc p a.untilt := by
  rw [θ,RingHom.comp_apply,fontaineTheta_teichmuller]

@[simp] theorem theta_bracket (x : O p) : θ p (bracket x) = inc p x := by
  rw [bracket,theta_teich,untilt_roots]

@[simp] theorem theta_xi (p : ℕ) [Fact p.Prime] : θ p (ξ p) = 0 := by
  rw [ξ,map_sub,theta_bracket,map_natCast,map_natCast,sub_self]

theorem theta_bound (w : W p) : ‖θ p w‖ ≤ 1 := bounded _

theorem initial_xi (p : ℕ) [Fact p.Prime] :
    constantCoeff (ξ p) = -roots (p : O p) := by
  rw [ξ,bracket,map_sub,map_natCast,CharP.cast_eq_zero _ p,zero_sub,
    constantCoeff_apply,teichmuller_coeff_zero]

theorem xi_ne (p : ℕ) [Fact p.Prime] : ξ p ≠ 0 := by
  intro h
  have e := initial_xi p
  rw [h,map_zero,eq_comm,neg_eq_zero] at e
  have he := congrArg (fun a : Tilt p => inc p a.untilt) e
  simp only [untilt_roots,untilt_zero,map_natCast,map_zero] at he
  exact p_ne p he

theorem theta_step (w : RingHom.ker (θ p)) :
    ∃ b : W p, ∃ v : RingHom.ker (θ p), w.val = ξ p*b+p*v.val := by
  have hw : θ p w.val = 0 := w.property
  have hz : fontaineTheta (O p) p w.val = 0 :=
    inc_injective (hw.trans (map_zero _).symm)
  have hc : (p : O p) ∣ (constantCoeff w.val).untilt := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,
      PreTilt.mk_untilt_eq_coeff_zero,constantCoeff_apply,← mk_fontaineTheta,hz,map_zero]
  obtain ⟨a,ha⟩ := tilt_dvd (y:=roots (p : O p)) (x:=constantCoeff w.val)
    (by rw [untilt_roots]; exact norm_of_dvd hc)
  let b := -teichmuller p a
  have hd : (p : W p) ∣ w.val - ξ p*b := by
    rw [← Ideal.mem_span_singleton,mem_span_p_iff_coeff_zero_eq_zero,
      ← constantCoeff_apply,map_sub,map_mul,initial_xi,ha]
    unfold b
    rw [map_neg,constantCoeff_apply,teichmuller_coeff_zero,neg_mul_neg,sub_self]
  obtain ⟨v,hv⟩ := hd
  have h := congrArg (θ p) hv
  rw [map_sub,hw,map_mul,theta_xi,zero_mul,sub_zero,map_mul,map_natCast] at h
  exact ⟨b,⟨v,(mul_eq_zero.mp h.symm).resolve_left (p_ne p)⟩,
    (sub_eq_iff_eq_add'.mp hv)⟩

/-- Exact integral kernel, before any localization. -/
theorem theta_zero (w : W p) : θ p w = 0 ↔ ξ p ∣ w := by
  refine ⟨lift_division (p : W p) (ξ p) (RingHom.ker (θ p)) theta_step w, ?_⟩
  rintro ⟨a,rfl⟩
  rw [map_mul,theta_xi,zero_mul]

theorem theta_ker (p : ℕ) [Fact p.Prime] :
    RingHom.ker (θ p) = Ideal.span {ξ p} := by
  ext w
  rw [RingHom.mem_ker,theta_zero,Ideal.mem_span_singleton]

end Curvy.PrimeOrders.LocalX.Periods
end
