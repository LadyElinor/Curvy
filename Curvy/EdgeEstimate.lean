module

public import Curvy.DiskEstimate

/-! # Heights separated from the zeros and the horizontal edge bound -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology Set ZeroTail JensenCount ZetaGrowth SpectralTransform
open scoped Real ContDiff
noncomputable section

theorem grid_gap_for {ι : Type*} (height : ι → ℝ) (s : Finset ι) (B : ℝ) :
    ∃ T ∈ Icc B (B+1), ∀ p ∈ s, 1 ≤ 3 * (s.card + 1 : ℝ) * |T - height p| := by
  classical
  let D := (s.card : ℝ) + 1
  let t (j : ℕ) := B + j / D
  have hd : 0 < D := by unfold D; positivity
  by_contra! h
  have bad (j : ℕ) (hj : j ∈ Finset.range (s.card+1)) :
      ∃ p : {p // p ∈ s}, 3 * D * |t j - height p.val| < 1 := by
    have hj' : (j : ℝ) < D := by unfold D; exact_mod_cast Finset.mem_range.mp hj
    obtain ⟨p, hp, he⟩ := h (t j) ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right ((div_lt_one hd).mpr hj').le _⟩
    exact ⟨⟨p,hp⟩,he⟩
  have ex (i : Fin (s.card+1)) := bad i.val (Finset.mem_range.mpr i.isLt)
  choose f hf using ex
  have hlt : ∀ i j, i < j → f i ≠ f j := by
    intro i j hij he
    have hi := hf i
    rw [he] at hi
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have ha : 1 ≤ D * (t j - t i) := by
      unfold t
      field_simp
      linarith
    have hb : t j - t i ≤ |t j - height (f j).val| + |t i - height (f j).val| := by
      linarith [le_abs_self (t j - height (f j).val), neg_le_abs (t i - height (f j).val)]
    linarith [mul_le_mul_of_nonneg_left hb hd.le, hf j]
  have hin : Function.Injective f := fun i j he => le_antisymm
    (le_of_not_gt fun h => hlt j i h he.symm) (le_of_not_gt fun h => hlt i j h he)
  simpa using Fintype.card_le_of_injective f hin

theorem grid_gap (s : Finset ZeroTail.Zero) (B : ℝ) :
    ∃ T ∈ Icc B (B+1), ∀ p ∈ s, 1 ≤ 3 * (s.card + 1 : ℝ) * |T - height p| := by
  exact grid_gap_for height s B

def gapRate := 3 * (64 * countConstant + 1)

theorem gapRate_pos : 0 < gapRate := by
  unfold gapRate
  linarith [countConstant_pos]

def Separated (T : ℝ) : Prop :=
  ∀ p ∈ below (4*T), 1 ≤ gapRate * T^2 * |T - height p|

theorem separated_exists {B : ℝ} (hb : 2 ≤ B) :
    ∃ T ∈ Icc B (B+1), Separated T := by
  let s := below (8*B)
  obtain ⟨T, ht, he⟩ := grid_gap s B
  have hcard : (s.card : ℝ) ≤ countConstant * (8*B)^2 := by
    refine le_trans ?_ (quadratic_count _ (by linarith : 1 ≤ 8*B))
    calc
      _ = ∑ _p ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, order p := by
        apply Finset.sum_le_sum
        intro p _
        have h := order_pos p
        unfold order at *
        exact_mod_cast (show 1 ≤ analyticOrderNatAt riemannZeta p.val by exact_mod_cast h)
  refine ⟨T, ht, fun p hp => ?_⟩
  have hmem : p ∈ s := mem_below.mpr (by linarith [mem_below.mp hp, ht.2])
  refine (he p hmem).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ B) ht.1 2
  unfold gapRate
  nlinarith [mul_le_mul_of_nonneg_left hsq countConstant_pos.le, ht.1]

theorem Separated.clear {T : ℝ} (h : Separated T) (ht : 2 ≤ T) : Clear T := by
  intro p he
  have hh := h p (mem_below.mpr (by linarith))
  norm_num [he] at hh

def diskRate := 3 * growthRate + 81
theorem diskRate_pos : 0 < diskRate := by unfold diskRate; linarith [growthRate_pos]

theorem regular_bound {T : ℝ} (ht : 2 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 2*T)
    (hne : ∀ p ∈ below (4*T), z ≠ p.val) :
    ‖logDeriv regular z‖ ≤ 6 * (diskRate*T^2) +
      ∑ p ∈ below (4*T), order p / ‖z-p.val‖ := by
  have hp : 0 < T := by linarith
  have hm := diskRate_pos
  refine disk_estimate regular_diff (by simp [regular]) (by linarith) (by positivity)
    ?_ _ ?_ ?_ hz hne
  · intro w hw
    refine (outer_bound (T := 3*T) (by linarith) (by linarith : ‖w‖ ≤ _)).trans ?_
    apply Real.exp_le_exp.mpr
    unfold diskRate
    have h := Real.log_le_sub_one_of_pos (show 0 < 3*(3*T) by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h hp.le,
      mul_le_mul_of_nonneg_left (show T ≤ T^2 by nlinarith) growthRate_pos.le]
  · intro p h
    have h1 : p.val ≠ 1 := fun e => by simpa [e] using p.property.2.2
    have hn := zeta_analyticOrderAt_ne_top h1
    have he := same_order p.property.2.1 p.property.2.2
    refine ⟨?_, ?_, he.trans (Nat.cast_analyticOrderNatAt hn).symm⟩
    · have hh := norm_le_abs_re_add_abs_im p.val
      rw [abs_of_pos p.property.2.1] at hh
      have hu := mem_below.mp h
      unfold height at hu
      linarith [p.property.2.2]
    · apply (regular_diff.analyticAt _).analyticOrderAt_ne_zero.mp
      rw [he]
      exact (analyticOn_riemannZeta _ h1).analyticOrderAt_ne_zero.mpr p.property.1
  · intro w hw h0
    let p : ZeroTail.Zero := ⟨w, regular_zero_strip h0⟩
    exact ⟨p, mem_below.mpr ((abs_im_le_norm w).trans hw.le), rfl⟩

def edgeRate := 6 * diskRate + 16 * countConstant * gapRate + 2

theorem edgeRate_pos : 0 < edgeRate := by
  unfold edgeRate
  have := diskRate_pos
  have := countConstant_pos
  have := gapRate_pos
  positivity

theorem edge_estimate {T : ℝ} (ht : 2 ≤ T) (hs : Separated T) : EdgeBound edgeRate T 4 := by
  intro y hy x hx
  rw [uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 3/2)] at hx
  let z := line x y
  have hp : 0 < T := by linarith
  have hz : ‖z‖ ≤ 2*T := by
    have h := norm_le_abs_re_add_abs_im z
    unfold z at h
    rw [line_re, line_im, hy] at h
    have ha : |x| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    exact h.trans (by linarith)
  have hsep (p : ZeroTail.Zero) (h : p ∈ below (4*T)) :
      1 ≤ gapRate * T ^ 2 * ‖z - p.val‖ := by
    refine (hs p h).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg gapRate_pos.le (sq_nonneg _)))
    have hu := abs_im_le_norm (z - p.val)
    rw [sub_im, show z.im = y from line_im _ _] at hu
    rw [← hy, height]
    exact (abs_abs_sub_abs_le_abs_sub y p.val.im).trans hu
  have hne (p : ZeroTail.Zero) (h : p ∈ below (4*T)) : z ≠ p.val := by
    intro e
    have := hsep p h
    norm_num [e] at this
  have hr : regular z ≠ 0 := by
    intro h
    let p : ZeroTail.Zero := ⟨z, regular_zero_strip h⟩
    exact hne p (mem_below.mpr ((abs_im_le_norm z).trans (by linarith))) rfl
  have hsum : ∑ p ∈ below (4*T), order p / ‖z-p.val‖ ≤
      16 * countConstant * gapRate * T ^ 4 := by
    calc
      _ ≤ ∑ p ∈ below (4*T), order p * (gapRate*T^2) := by
        apply Finset.sum_le_sum
        intro p h
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀
          (norm_pos_iff.mpr (sub_ne_zero.mpr (hne p h)))).mpr (hsep p h))
          (order_pos p).le
      _ = (∑ p ∈ below (4*T), order p) * (gapRate*T^2) := (Finset.sum_mul ..).symm
      _ ≤ countConstant * (4*T)^2 * (gapRate*T^2) :=
        mul_le_mul_of_nonneg_right (quadratic_count _ (by linarith))
          (mul_nonneg gapRate_pos.le (sq_nonneg _))
      _ = _ := by ring
  have h0 : 1 ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    rw [show z.im = y from line_im _ _, hy] at h
    linarith
  have h1 : 1 ≤ ‖z-1‖ := by
    have h := abs_im_le_norm (z-1)
    rw [sub_im, one_im, sub_zero, show z.im = y from line_im _ _, hy] at h
    linarith
  have hinv (w : ℂ) (hw : 1 ≤ ‖w‖) : ‖1/w‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_self zero_le_one hw
  change ‖logDeriv completedRiemannZeta z‖ ≤ _
  rw [hy, pole_split (norm_pos_iff.mp (by linarith : 0 < ‖z‖))
    (sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖z-1‖))) hr]
  refine (norm_sub_le _ _).trans ((add_le_add (regular_bound ht hz hne) (norm_add_le _ _)).trans ?_)
  have h2 : 1 ≤ T^2 := one_le_pow₀ (by linarith)
  have h4 : T^2 ≤ T^4 := pow_le_pow_right₀ (by linarith) (by decide)
  unfold edgeRate
  linarith [hinv _ h0, hinv _ h1, mul_le_mul_of_nonneg_left h4 diskRate_pos.le]

theorem good_rectangles :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ n, 0 < r n ∧ Clear (r n) ∧ EdgeBound edgeRate (r n) 4 := by
  choose r hr hs using fun n : ℕ => separated_exists (B := n+2) (by simp)
  refine ⟨r, ?_, fun n => ?_⟩
  · apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    exact fun n => by linarith [(hr n).1]
  · have ht : 2 ≤ r n := by linarith [(hr n).1, Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith, (hs n).clear ht, edge_estimate ht (hs n)⟩

/-- The explicit formula for real even smooth compactly supported time tests. -/
theorem explicit_formula {f : ℝ → ℝ} (hg : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (he : Function.Even f) :
    (∑' z, term (liftTest f) z) = primeSum f + realPlace (liftTest f) + poleSum (liftTest f) := by
  obtain ⟨r, hr, h⟩ := good_rectangles
  exact comparison_of_rectangles hg hc he hr edgeRate_pos.le
    (Eventually.of_forall fun n => (h n).2.2)
    (Eventually.of_forall fun n => finite_formula (lift_smooth hg).continuous (lift_compact hc)
      (h n).1 (h n).2.1)

end
end Curvy.Contour
