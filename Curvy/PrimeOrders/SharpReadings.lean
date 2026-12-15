module

public import Curvy.PrimeOrders.CompletedReadings

/-! # Sharp isolated pivot products at a realized scale
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {s t : ℂ_[p]} {r : ℝ}

def centre (x : ℂ_[p]) := coord x (-D x)
def pure (x : ℂ_[p]) := coord 0 x

theorem centre_fits {x : ℂ_[p]} (h : ‖x‖ ≤ r) : Fits r (centre x) :=
  ⟨h,by rw [centre,coord_snd,coord_fst,neg_add_cancel,norm_zero];exact (norm_nonneg _).trans h⟩

theorem pure_fits {x : ℂ_[p]} (h : ‖x‖ ≤ r) : Fits r (pure x) :=
  ⟨by rw [pure,coord_fst,norm_zero];exact (norm_nonneg _).trans h,
   by rw [pure,coord_snd,coord_fst,D_zero,add_zero];exact h⟩

theorem axes (s : ℂ_[p]) (t : ℂ_[p]) :
    ∃ a b : Column p, Allowed ‖t‖ a ∧ Allowed ‖t‖ b ∧ (output s b).fst = 0 ∧
      ‖(output s a).fst‖ = radius s ‖t‖ ∧ ‖(output s b).snd‖ = radius s ‖t‖ := by
  have h : ‖t⁻¹‖ ≤ ‖t‖⁻¹ := (norm_inv _).le
  have h₀ : ‖(0 : ℂ_[p])‖ ≤ ‖t‖ := by simp
  have h₁ : ‖(0 : ℂ_[p])‖ ≤ ‖t‖⁻¹ := by simp
  rcases le_total ‖t‖ (‖s‖/‖t‖) with he|he
  · refine ⟨(centre 0,centre t⁻¹),(pure 0,pure t⁻¹),⟨centre_fits h₀,centre_fits h⟩,
      ⟨pure_fits h₀,pure_fits h⟩,?_⟩
    rw [div_eq_mul_inv] at he
    simp [first_eq,second_eq,centre,pure,radius,norm_mul,div_eq_mul_inv,he]
  · refine ⟨(centre t,centre 0),(pure t,pure 0),⟨centre_fits le_rfl,centre_fits h₁⟩,
      ⟨pure_fits le_rfl,pure_fits h₁⟩,?_⟩
    simp [first_eq,second_eq,centre,pure,radius,max_eq_left he]

theorem free_kernel (s : ℂ_[p]) (hr : 0 < r) {y : ℂ_[p]} (hy : radius s r * ‖y‖ ≤ 1) :
    ∃ b, Allowed r b ∧ (output s b).fst = 0 ∧ b.2.fst = y := by
  rw [radius,max_mul_of_nonneg _ _ (norm_nonneg _),div_mul_eq_mul_div,max_le_iff,
    div_le_iff₀ hr,one_mul,← norm_mul] at hy
  refine ⟨(centre (-(s*y)),centre y),⟨centre_fits (by rw [norm_neg];exact hy.2),
    centre_fits ?_⟩,by simp [first_eq,centre],rfl⟩
  rw [← one_div,le_div_iff₀ hr,mul_comm]
  exact hy.1

theorem best_second (s : ℂ_[p]) (ht : t ≠ 0) :
    ∃ b, Allowed ‖t‖ b ∧ (output s b).fst = 0 ∧
      radius s ‖t‖ * ‖(output s b).snd‖ = peak s ‖t‖ := by
  obtain ⟨a,b,ha,hb,hk,h₁,h₂⟩ := axes s t
  have hr := norm_pos_iff.mpr ht
  have hM := radius_pos s hr
  rcases le_or_gt ‖D s‖ ((radius s ‖t‖)^2) with hd|hd
  · exact ⟨b,hb,hk,by rw [h₂,peak,max_eq_left hd,sq]⟩
  let y := (output s a).fst⁻¹
  have hy : radius s ‖t‖ * ‖y‖ = 1 := by
    unfold y
    rw [norm_inv,h₁,mul_inv_cancel₀ hM.ne']
  obtain ⟨v,hv,hz,he⟩ := free_kernel s hr hy.le
  refine ⟨v,hv,hz,le_antisymm (h₁ ▸ peak_bound hr ha hv hz) ?_⟩
  have h := kernel_residual hv hz
  rw [he,norm_sub_rev] at h
  have hh := (perturb (h.trans (le_max_left _ ‖(output s v).snd‖))).mpr (le_max_right _ _)
  rw [norm_mul] at hh
  have e := mul_le_mul_of_nonneg_left hh hM.le
  rw [← mul_assoc,hy,one_mul,mul_max_of_nonneg _ _ hM.le,← sq] at e
  rw [peak,max_eq_right hd.le]
  exact (le_max_iff.mp e).resolve_left hd.not_ge

theorem sharp (s : ℂ_[p]) (ht : t ≠ 0) :
    IsGreatest (products s ‖t‖) (peak s ‖t‖) := by
  obtain ⟨a,_,ha,_,_,he,_⟩ := axes s t
  obtain ⟨b,hb,hk,h⟩ := best_second s ht
  refine ⟨⟨a,b,ha,hb,hk,by rw [he,h]⟩,?_⟩
  rintro _ ⟨c,d,hc,hd,hz,rfl⟩
  exact peak_bound (norm_pos_iff.mpr ht) hc hd hz

/-- The maximum uses two genuine Witt inputs, each in its own reading. -/
theorem pivot_max {T : Layer p} (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (s : ℂ_[p]) :
    IsGreatest (pivots s T) (peak s ‖T.fst‖) := by
  rw [pivot_range hT hn]
  exact sharp s hn

end Curvy.PrimeOrders.LocalX.Periods
end
