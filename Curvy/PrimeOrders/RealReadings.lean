module

public import Curvy.PrimeOrders.SharpReadings

/-! # Sharp passage to real weights

Use density of the value group on the two axes and on the kernel.
Only the norm envelope needs to be continuous.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Real Coefficients
variable {p : ℕ} [Fact p.Prime] {s : ℂ_[p]} {r k c : ℝ}

theorem rational_scale (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ∃ t : ℂ_[p], ‖t‖ = size p q := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p:ℂ_[p])^q.num) q.den_pos
  have hn : x ≠ 0 := fun h => zpow_ne_zero _ (p_ne p)
    (hx.symm.trans (by rw [h,zero_pow q.den_ne_zero]))
  refine ⟨x, log_injOn_pos (norm_pos_iff.mpr hn) (exp_pos _) ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℝ) |>.mpr q.den_ne_zero)
  rw [← log_pow,← norm_pow,hx,norm_zpow,norm_p,log_zpow,log_inv,size,log_exp,
    ThreeSites.L,Rat.cast_def]
  have : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  field_simp

theorem size_continuous (p : ℕ) : Continuous (size p) := by
  unfold size
  fun_prop

theorem between (p : ℕ) [Fact p.Prime] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x : ℂ_[p], a < ‖x‖ ∧ ‖x‖ < b := by
  have hp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  let m := (a+b)/2
  have hm : 0 < m := by unfold m; linarith
  have hv : size p (-(log m / log p)) = m := by
    rw [size,ThreeSites.L,neg_neg,div_mul_cancel₀ _ hp.ne',exp_log hm]
  have ho := (isOpen_Ioo (a:=a) (b:=b)).preimage (size_continuous p)
  obtain ⟨_,hq,⟨q,rfl⟩⟩ := Rat.denseRange_cast.inter_open_nonempty _
    ho ⟨-(log m / log p),by rw [Set.mem_preimage,hv]; unfold m; constructor <;> linarith⟩
  obtain ⟨x,hx⟩ := rational_scale p q
  exact ⟨x,by rw [hx];exact hq⟩

private theorem transfer_ball (hr : 0 < r) (hk : 0 ≤ k)
    (h : ∀ x : ℂ_[p], ‖x‖ ≤ r → ‖x‖*k ≤ c) : r*k ≤ c := by
  have hc : 0 ≤ c := by simpa using h 0 (by simpa using hr.le)
  rcases hk.eq_or_lt with he|hk
  · rwa [← he,mul_zero]
  by_contra! hlt
  obtain ⟨x,ha,hb⟩ := between p (div_nonneg hc hk.le) ((div_lt_iff₀ hk).mpr hlt)
  exact ((div_lt_iff₀ hk).mp ha).not_ge (h x hb.le)

theorem transfer_first (hr : 0 < r) (hk : 0 ≤ k)
    (h : ∀ a, Allowed r a → ‖(output s a).fst‖*k ≤ c) : radius s r*k ≤ c := by
  have h₀ : ‖(0 : ℂ_[p])‖ ≤ r := by simpa using hr.le
  have h₁ : ‖(0 : ℂ_[p])‖ ≤ r⁻¹ := by simp [hr.le]
  rw [radius,max_mul_of_nonneg _ _ hk]
  apply max_le
  · apply transfer_ball (p:=p) hr hk
    intro x hx
    simpa [first_eq,centre] using h (centre x,centre 0) ⟨centre_fits hx,centre_fits h₁⟩
  · rw [div_eq_mul_inv,mul_comm ‖s‖,mul_assoc]
    apply transfer_ball (p:=p) (inv_pos.mpr hr) (mul_nonneg (norm_nonneg _) hk)
    intro y hy
    simpa [first_eq,centre,norm_mul,mul_comm,mul_left_comm,mul_assoc] using
      h (centre 0,centre y) ⟨centre_fits h₀,centre_fits hy⟩

/-- At every real radius the same formula gives the least upper bound.
No assertion that a non-value-group radius is attained is required. -/
theorem real_peak (s : ℂ_[p]) (hr : 0 < r) : IsLUB (products s r) (peak s r) := by
  constructor
  · rintro _ ⟨a,b,ha,hb,hz,rfl⟩
    exact peak_bound hr ha hb hz
  intro c hc
  have hm := radius_pos s hr
  have second (b : Column p) (hb : Allowed r b) (hz : (output s b).fst = 0) :
      radius s r*‖(output s b).snd‖ ≤ c :=
    transfer_first hr (norm_nonneg _) fun a ha => hc ⟨a,b,ha,hb,hz,rfl⟩
  have hbase : radius s r*radius s r ≤ c := by
    apply transfer_first (s:=s) hr hm.le
    intro a ha
    have h := second (pure a.1.fst,pure a.2.fst) ⟨pure_fits ha.1.1,pure_fits ha.2.1⟩
      (by simp [pure,first_eq])
    rw [mul_comm]
    simpa only [first_eq,second_eq,pure,coord_snd] using h
  refine max_le (by rw [sq];exact hbase) ?_
  rw [← inv_mul_cancel_left₀ hm.ne' ‖D s‖]
  apply transfer_ball (p:=p) (inv_pos.mpr hm) (mul_nonneg hm.le (norm_nonneg _))
  intro y hy
  obtain ⟨b,hb,hz,he⟩ := free_kernel s hr
    ((mul_le_mul_of_nonneg_left hy hm.le).trans (mul_inv_cancel₀ hm.ne').le)
  have h := kernel_residual hb hz
  rw [he,norm_sub_rev] at h
  have hh := (perturb (h.trans (le_max_left _ ‖(output s b).snd‖))).mpr (le_max_right _ _)
  rw [norm_mul] at hh
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hh hm.le).trans ?_
  rw [mul_max_of_nonneg _ _ hm.le]
  exact max_le hbase (second b hb hz)

def profile (s : ℂ_[p]) (z : ℝ) := peak s (size p (z/2))

theorem profile_continuous (s : ℂ_[p]) : Continuous (profile s) := by
  unfold profile peak radius size
  fun_prop (disch := exact fun _ => (exp_pos _).ne')

theorem profile_unique (s : ℂ_[p]) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ q : ℚ, f q = profile s q) : f = profile s :=
  Rat.denseRange_cast.equalizer hf (profile_continuous s) (funext h)

end Curvy.PrimeOrders.LocalX.Periods
end
