module

public import Curvy.PrimeWindow.Moments
public import Curvy.ThetaHeight
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Two disks for the window argument

Choose a nearest zero from far out on the real axis. Moving halfway
towards it breaks any ties. The disk with the same radius about the
real projection of the new center is strictly inside the old disk.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Complex Metric Set
noncomputable section

structure Isolated (β : ℝ) (w p : ℂ) : Prop where
  big : 1000 ≤ w.re
  zero : riemannZeta p = 0
  strip : β < p.re ∧ p.re < 1
  pos : 0 < ‖w-p‖
  gap : ‖w-p‖ < w.re - β
  unique : ∀ z, ‖z‖ ≤ ‖w-p‖ → riemannZeta (w-z) = 0 → z = w-p
  free : ∀ z, ‖z‖ ≤ ‖w-p‖ → riemannZeta ((w.re:ℂ)-z) ≠ 0

variable {β : ℝ} {u : ℂ}

private theorem nearest (hb : 0 < β) (hu : riemannZeta u = 0) (h : β < u.re) :
    ∃ (a : ℝ) (p : ℂ), 2000 ≤ a ∧ riemannZeta p = 0 ∧ ‖(a:ℂ)-p‖ < a-β ∧
      ∀ z, riemannZeta z = 0 → ‖(a:ℂ)-p‖ ≤ ‖(a:ℂ)-z‖ := by
  have hu' : u.re < 1 := lt_of_not_ge fun e => riemannZeta_ne_zero_of_one_le_re e hu
  have hpos := sub_pos.mpr h
  let a := 2001 + ‖u‖^2 / (u.re-β)
  have ha : 2000 ≤ a := by unfold a; linarith [div_nonneg (sq_nonneg ‖u‖) hpos.le]
  have hw : ‖(a:ℂ)-u‖ < a-β := by
    have hx : (a-2001)*(u.re-β) = ‖u‖^2 := by
      unfold a
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hpos.ne']
    rw [Complex.sq_norm, normSq_apply] at hx
    apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    nlinarith [sq_nonneg u.im, sq_nonneg u.re]
  let S := (isCompact_closedBall (a:ℂ) (a-β)).inter_riemannZetaZeros_finite
  have mem (z : ℂ) : z ∈ S.toFinset ↔ ‖(a:ℂ)-z‖ ≤ a-β ∧ riemannZeta z = 0 := by
    rw [S.mem_toFinset, mem_inter_iff, mem_closedBall, dist_comm, dist_eq_norm,
      mem_riemannZetaZeros]
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image S.toFinset (fun z => ‖(a:ℂ)-z‖)
    ⟨u, (mem _).mpr ⟨hw.le,hu⟩⟩
  have hd := (hm _ ((mem _).mpr ⟨hw.le,hu⟩)).trans_lt hw
  refine ⟨a,p,ha,((mem _).mp hp).2,hd,fun z hz => ?_⟩
  by_cases hle : ‖(a:ℂ)-z‖ ≤ a-β
  · exact hm _ ((mem _).mpr ⟨hle,hz⟩)
  · exact hd.le.trans (le_of_not_ge hle)

theorem isolate (hb : 0 < β) (hu : riemannZeta u = 0) (h : β < u.re) :
    ∃ w p, Isolated β w p := by
  obtain ⟨a,p,ha,hp,hd,hm⟩ := nearest hb hu h
  have hl : β < p.re := by
    have he := Complex.re_le_norm ((a:ℂ)-p)
    rw [sub_re,ofReal_re] at he
    linarith
  have ht : p.re < 1 := lt_of_not_ge fun e => riemannZeta_ne_zero_of_one_le_re e hp
  have hi : 293/7 < p.im^2 := Geometry.height_sq_gt
    ⟨p,(Geometry.point_iff _).mpr ⟨hp,hb.trans hl,ht⟩⟩
  let w := ((a:ℂ)+p)/2
  let b := w-p
  have hr : w.re = (a+p.re)/2 := by simp [w]
  have he : ‖(a:ℂ)-p‖ = 2*‖b‖ := by
    rw [show (a:ℂ)-p = 2*b by unfold b w; ring, norm_mul, norm_ofNat]
  have hv : ‖(a:ℂ)-(w.re:ℂ)‖ < ‖b‖ := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a-w.re)]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    have hh := congrArg (fun x : ℝ => x^2) he
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, mul_pow] at hh
    rw [hr]
    nlinarith
  refine ⟨w,p,?_⟩
  constructor
  · linarith
  · exact hp
  · exact ⟨hl,ht⟩
  · exact (norm_nonneg _).trans_lt hv
  · change ‖b‖ < _; linarith
  · intro z hz hz'
    have hmin := hm _ hz'
    rw [he, show (a:ℂ)-(w-z) = b+z by unfold b w; ring] at hmin
    change ‖z‖ ≤ ‖b‖ at hz
    have heq : ‖b+z‖^2 + ‖b-z‖^2 = 2*‖b‖^2 + 2*‖z‖^2 := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im]
      ring
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (b-z), norm_nonneg b, norm_nonneg z]
  · intro z hz hz'
    have hmin := hm _ hz'
    rw [he, show (a:ℂ)-(w.re-z) = (a:ℂ)-w.re+z by ring] at hmin
    exact (not_lt_of_ge hmin) ((norm_add_le _ _).trans_lt
      (by change ‖z‖ ≤ ‖b‖ at hz; linarith))

theorem larger_disk {d : ℝ} {f : ℂ → ℂ} (hd : 0 < d)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 d)) :
    ∃ r > d, AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ,hδ,h⟩ := (isCompact_closedBall (0:ℂ) d).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) (show closedBall 0 d ⊆ _ from fun x hx => hf x hx)
  rw [cthickening_closedBall hδ.le hd.le] at h
  exact ⟨δ+d,by linarith,fun _ hx => h hx⟩

end
end Curvy.PrimeWindow
