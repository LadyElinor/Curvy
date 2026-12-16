module

public import Curvy.ContourTest

/-! # Rectangle estimates for weighted logarithmic derivatives -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set SpectralTransform
open scoped ContDiff
noncomputable section

@[simp] theorem line_re (x y : ℝ) : (line x y).re = x := by simp [line]
@[simp] theorem line_im (x y : ℝ) : (line x y).im = y := by simp [line]

def vertical (F : ℂ → ℂ) (a : ℝ) := ∫ u : ℝ, F (line a u)
def segment (F : ℂ → ℂ) (a R : ℝ) := ∫ u : ℝ in -R..R, F (line a u)
def across (F : ℂ → ℂ) (a b y : ℝ) := ∫ x : ℝ in a..b, F (line x y)
def boundary (F : ℂ → ℂ) (a b R : ℝ) :=
  across F a b (-R) - across F a b R + I * segment F b R - I * segment F a R

theorem boundary_zero {F : ℂ → ℂ} {a b : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z) (R : ℝ) :
    boundary F a b R = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (line a (-R)) (line b R)
    (fun z hz => (hd z (by simpa only [line_re] using (mem_reProdIm.mp hz).1)).differentiableWithinAt)
  simp only [line_re, line_im, smul_eq_mul] at h
  exact h

variable {g : ℝ → ℂ}

theorem test_decay (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ)
    {x : ℝ} (hx : |x - 1/2| ≤ 1) (y : ℝ) :
    |y| ^ k * ‖test g (line x y)‖ ≤ StripDecay.constant g k := by
  let w := (line x y - 1/2) / I
  have hw : |w.im| ≤ 1 := by simpa [w, div_eq_mul_inv, inv_I, abs_sub_comm (2⁻¹ : ℝ)] using hx
  have hy : |y| ≤ ‖w‖ := by simpa [w, div_eq_mul_inv, inv_I] using abs_re_le_norm w
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy k)
    (norm_nonneg _)).trans (StripDecay.strip_decay hg hc k w hw)

theorem across_bound (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {a b y C : ℝ} {L : ℂ → ℂ} {k : ℕ} (hC : 0 ≤ C)
    (hx : ∀ x ∈ uIcc a b, |x - 1/2| ≤ 1) (hy : 0 < |y|)
    (hl : ∀ x ∈ uIcc a b, ‖L (line x y)‖ ≤ C * |y| ^ k) :
    ‖across (fun z => L z * test g z) a b y‖ ≤
      C * StripDecay.constant g (k+1) / |y| * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hm
  have h := uIoc_subset_uIcc hm
  rw [norm_mul, le_div_iff₀ hy]
  calc
    _ ≤ C * |y| ^ k * ‖test g (line x y)‖ * |y| := by gcongr; exact hl x h
    _ = C * (|y| ^ (k+1) * ‖test g (line x y)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (test_decay hg hc _ (hx _ h) _) hC

theorem boundary_limit {L : ℂ → ℂ} {a b C : ℝ} {k : ℕ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ha : Integrable fun u => L (line a u) * test g (line a u))
    (hb : Integrable fun u => L (line b u) * test g (line b u))
    (hx : ∀ x ∈ uIcc a b, |x - 1/2| ≤ 1) (hC : 0 ≤ C)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    (hr : Tendsto r l atTop)
    (hl : ∀ᶠ i in l, ∀ y : ℝ, |y| = r i → ∀ x ∈ uIcc a b, ‖L (line x y)‖ ≤ C * |y| ^ k) :
    let f := fun z => L z * test g z
    Tendsto (fun i => boundary f a b (r i)) l (𝓝 (I * vertical f b - I * vertical f a)) := by
  let f := fun z => L z * test g z
  have hside (y : ι → ℝ) (he : ∀ᶠ i in l, |y i| = r i) :
      Tendsto (fun i => across f a b (y i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := (tendsto_const_nhds (x := C * StripDecay.constant g (k+1))).div_atTop hr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun i => C * StripDecay.constant g (k+1) / r i * |b - a|) l (𝓝 0) by
        simpa using h0.mul_const |b-a|)
    filter_upwards [he, hl, hr.eventually (eventually_gt_atTop 0)] with i hi hh hp
    simpa only [hi] using across_bound hg hc hC hx (show 0 < |y i| by rwa [hi]) (hh _ hi)
  have he := hr.eventually (eventually_ge_atTop 0)
  have hm := hside (fun i => -r i) (he.mono fun i hi => by simp [abs_of_nonneg hi])
  have hp := hside r (he.mono fun i hi => abs_of_nonneg hi)
  have hneg := tendsto_neg_atTop_atBot.comp hr
  have hv := ((hm.sub hp).add ((intervalIntegral_tendsto_integral hb hneg hr).const_mul I)).sub
    ((intervalIntegral_tendsto_integral ha hneg hr).const_mul I)
  rw [sub_zero, zero_add] at hv
  exact hv

end
end Curvy.Contour
