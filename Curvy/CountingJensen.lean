module

public import Curvy.CountingTurns
public import Curvy.ZetaHalfPlane

/-! # A logarithmic bound for horizontal changes of argument

Jensen's inequality on concentric disks of radii 1 and 5/4 centered
at 3/2 counts the crossings without a zero-spacing hypothesis.
-/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Contour Metric MeromorphicOn
open scoped Real
noncomputable section

private theorem distinct_bound {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (ha : AnalyticOnNhd ℂ f (closedBall c 1)) (hc : f c ≠ 0)
    (p : Fin n → ℂ) (hi : Function.Injective p)
    (hz : ∀ i, p i ∈ closedBall c 1 ∧ f (p i) = 0) :
    (n:ℝ) ≤ ((∑ᶠ z, divisor f (closedBall c 1) z : ℤ) : ℝ) := by
  classical
  let D := divisor f (closedBall c 1)
  have hf : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall ..)
  let U := Finset.univ.image p
  have hd : ∀ z ∈ U, (1:ℤ) ≤ D z := by
    intro z hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    have ht := ha.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall ..).isPreconnected
      (mem_closedBall_self (by norm_num)) (hz i).1 (by
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hc)]; simp)
    have hp := ENat.toNat_pos ((ha _ (hz i).1).analyticOrderAt_ne_zero.mpr (hz i).2) ht
    unfold D
    rw [AnalyticOnNhd.divisor_apply ha (hz i).1]
    conv_rhs => rw [← ENat.natCast_toNat ht, ENat.map_natCast]
    simpa using (show (1:ℤ) ≤ (analyticOrderAt f (p i)).toNat by exact_mod_cast hp)
  let V := U ∪ hf.toFinset
  have hv : Function.support D ⊆ (V : Set ℂ) :=
    fun w hw => Finset.mem_union_right _ (hf.mem_toFinset.mpr hw)
  rw [finsum_eq_sum_of_support_subset D hv]
  have he : ∑ _ ∈ U, (1:ℤ) = n := by
    simp [U, Finset.card_image_of_injective _ hi]
  have hh : (n:ℤ) ≤ ∑ z ∈ V, D z := by
    rw [← he]
    exact (Finset.sum_le_sum hd).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun w _ _ => AnalyticOnNhd.divisor_nonneg ha w))
  exact_mod_cast hh

variable {T y : ℝ}
private theorem disk_data (ht : 4 ≤ T) (hy : |y| = T) {z : ℂ}
    (hz : z ∈ closedBall (3/2:ℂ) (5/4)) :
    1/4 ≤ (z+y*I).re ∧ 1 ≤ |(z+y*I).im| ∧ ‖z+y*I‖ ≤ 3+T := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hr := abs_re_le_norm (z-3/2)
  have hi := abs_im_le_norm (z-3/2)
  simp only [sub_re,sub_im,div_ofNat_re,div_ofNat_im,re_ofNat,im_ofNat,zero_div,sub_zero] at hr hi
  have h : ‖z‖ ≤ 3 := by
    have h := norm_sub_norm_le z (3/2)
    rw [norm_div,norm_ofNat,norm_ofNat] at h
    linarith
  refine ⟨by simp; linarith [(abs_le.mp (hr.trans hz)).1], ?_, ?_⟩
  · simp only [add_im,mul_I_im,ofReal_re]
    have h' := abs_sub (z.im+y) z.im
    rw [add_sub_cancel_left,hy] at h'
    linarith
  · apply (norm_add_le ..).trans
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,hy]; linarith

theorem paired_analytic (ht : 4 ≤ T) (hy : |y| = T) :
    AnalyticOnNhd ℂ (paired y) (closedBall (3/2) (5/4)) := by
  intro z hz
  have ha (t : ℝ) (h : |t| = T) : AnalyticAt ℂ (ratio t) z := by
    have hn : z+t*I ≠ 1 := by
      have hi := (disk_data ht h hz).2.1
      intro e; norm_num [e] at hi
    have hg : AnalyticAt ℂ (fun w : ℂ => w + t*I) z := analyticAt_id.add analyticAt_const
    have hh : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + t*I)) z :=
      (analyticOn_riemannZeta _ hn).comp (f := fun w => w + t*I) hg
    exact hh.div_const
  exact ((ha y hy).add (ha (-y) (by rw [abs_neg,hy]))).div_const

theorem paired_bound (ht : 4 ≤ T) (hy : |y| = T) {z : ℂ}
    (hz : z ∈ closedBall (3/2:ℂ) (5/4)) :
    ‖paired y z‖ ≤ 8*T * Real.exp eulerBound := by
  have h (t : ℝ) (h : |t| = T) : ‖ratio t z‖ ≤ 8*T * Real.exp eulerBound := by
    obtain ⟨ha,hb,hc⟩ := disk_data ht h hz
    rw [ratio,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (by linarith [zeta_growth ha hb]) (center_bound t)
      (norm_nonneg _) (by linarith)
  rw [paired,norm_div,norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith [h y hy,h (-y) (by rw [abs_neg,hy]),norm_add_le (ratio y z) (ratio (-y) z)]

theorem turn_jensen (ht : 4 ≤ T) (ho : offOrdinate T) (hy : |y| = T) :
    |(turn y).im| ≤ π * (1 + (Real.log 8 + eulerBound + Real.log T) / Real.log (5/4)) := by
  let n := ⌊|(turn y).im|/π⌋₊
  have h (k : Fin n) := crossing (by linarith : 0 < T) ho hy k.isLt
  choose p hp ha hz using h
  have hi : Function.Injective (fun i => (p i : ℂ)) := by
    intro i j he
    have he' := ofReal_injective he
    have e := (ha i).symm.trans ((congrArg (angle y) he').trans (ha j))
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (add_right_cancel e))
  have hm (i : Fin n) : (p i:ℂ) ∈ closedBall (3/2:ℂ) 1 := by
    rw [mem_closedBall,dist_eq_norm, ← ofReal_ofNat (n := 3), ← ofReal_ofNat (n := 2),
      ← ofReal_div,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hp i).1,(hp i).2]
  have he := paired_analytic ht hy
  have hc : paired y (3/2) ≠ 0 := (paired_center y).symm ▸ one_ne_zero
  have hl := distinct_bound (he.mono (closedBall_subset_closedBall (by norm_num))) hc
    _ hi (fun i => ⟨hm i,hz i⟩)
  have h0 : 0 ≤ eulerBound := tsum_nonneg fun _ => norm_nonneg _
  have hM : 1 ≤ 8*T * Real.exp eulerBound := by nlinarith [Real.one_le_exp h0]
  have hj := AnalyticOnNhd.sum_divisor_le (r := 1) (R := 5/4) (c := (3:ℂ)/2)
    (by norm_num) (by norm_num) hM
    (by rw [abs_of_pos (by norm_num : (0:ℝ) < 5/4)]; exact he) hc (by
      intro z h
      rw [abs_of_pos (by norm_num : (0:ℝ) < 5/4)] at h
      exact paired_bound ht hy (sphere_subset_closedBall h))
  have hpT : 0 < T := by linarith
  rw [abs_one,paired_center,norm_one,div_one, div_one,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hpT.ne',
    Real.log_exp,add_right_comm] at hj
  have hn : |(turn y).im| / π < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [mul_comm, ← div_le_iff₀ Real.pi_pos,add_comm]
  exact hn.le.trans (add_le_add_left (hl.trans hj) _)

end
end Curvy.Counting
