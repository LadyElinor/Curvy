module

public import Curvy.CountingGamma
public import Curvy.ThetaHeight
public import Curvy.TraceSymmetry

/-! # Counting with the unweighted completed rectangle

Pair heights by the functional equation and move the real-place term
to the central line. Only the three right-hand zeta edges remain.
-/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Contour ArchimedeanFactor
  SpectralTransform ZeroTail Geometry
open scoped Real
noncomputable section

def opposite (z : ZeroTail.Zero) := toZero (flip (toZero.symm z))

@[simp] theorem opposite_val (z : ZeroTail.Zero) : (opposite z).val = 1-z.val := rfl
@[simp] theorem opposite_twice (z : ZeroTail.Zero) : opposite (opposite z) = z :=
  Subtype.ext (sub_sub_cancel 1 z.val)
@[simp] theorem opposite_order (z : ZeroTail.Zero) : order (opposite z) = order z := by
  have h := depth_flip z.val
  rw [← opposite_val, show depth (opposite z).val = _ from depth_eq (toZero.symm (opposite z)),
    show depth z.val = _ from depth_eq (toZero.symm z)] at h
  exact congrArg Nat.cast h

theorem im_ne (z : ZeroTail.Zero) : z.val.im ≠ 0 := by
  have h : 293/7 < z.val.im^2 := height_sq_gt (toZero.symm z)
  intro e; rw [e] at h; norm_num at h

theorem clear_of_off {T : ℝ} (ho : offOrdinate T) : Clear T := by
  intro z
  have aux (u : ZeroTail.Zero) (h : 0 < u.val.im) : u.val.im ≠ T :=
    fun e => ho u.val ⟨u.property.1,u.property.2.1,u.property.2.2,h,e.le⟩ e
  rcases (im_ne z).lt_or_gt with h | h
  · rw [height,abs_of_neg h]
    simpa using aux (opposite z) (by simp [h])
  · rw [height,abs_of_pos h]; exact aux z h

theorem two_sided_count (T : ℝ) :
    ∑ z ∈ below T, order z = 2 * (zetaZeroCount T : ℝ) := by
  classical
  let p := fun z : ZeroTail.Zero => 0 < z.val.im
  have pos : ∑ z ∈ (below T).filter p, order z = (zetaZeroCount T : ℝ) := by
    rw [zetaZeroCount,zeroCountOn,Nat.cast_sum]
    refine Finset.sum_bij (fun z _ => z.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp hz
      rw [Set.Finite.mem_toFinset]
      exact ⟨z.property.1,z.property.2.1,z.property.2.2,hp,
        (le_abs_self _).trans (mem_below.mp h)⟩
    · intro s hs
      rw [Set.Finite.mem_toFinset] at hs
      obtain ⟨hz,hl,hu,hp,ht⟩ := hs
      exact ⟨⟨s,hz,hl,hu⟩, Finset.mem_filter.mpr ⟨mem_below.mpr
        (show |s.im| ≤ T by rwa [abs_of_pos hp]), hp⟩, rfl⟩
  have neg : ∑ z ∈ (below T).filter (fun z => ¬p z), order z =
      ∑ z ∈ (below T).filter p, order z := by
    refine Finset.sum_bij' (fun z _ => opposite z) (fun z _ => opposite z) ?_ ?_
      (fun z _ => opposite_twice z) (fun z _ => opposite_twice z)
      (fun z _ => (opposite_order z).symm)
    · intro z hz
      simp only [Finset.mem_filter,mem_below,p,height,opposite_val,sub_im,one_im,zero_sub,
        abs_neg,neg_pos,not_lt] at hz ⊢
      exact ⟨hz.1,lt_of_le_of_ne hz.2 (im_ne z)⟩
    · intro z hz
      simp only [Finset.mem_filter,mem_below,p,height,opposite_val,sub_im,one_im,zero_sub,
        abs_neg,not_lt] at hz ⊢
      exact ⟨hz.1, neg_nonpos.mpr hz.2.le⟩
  rw [← Finset.sum_filter_add_sum_filter_not (below T) p, neg,pos,two_mul]

theorem completed_count {T : ℝ} (ht : 0 < T) (ho : offOrdinate T) :
    Contour.boundary (logDeriv completedRiemannZeta) (-1/2) (3/2) T =
      2 * π * I * (2 * (zetaZeroCount T : ℂ) - 2) := by
  have h := entire_formula (H := fun _ => 1) (by fun_prop) ht (clear_of_off ho)
  simp only [mul_one,← ofReal_sum, two_sided_count, ofReal_mul,ofReal_ofNat, ofReal_natCast,
    one_add_one_eq_two] at h
  exact h

theorem zeta_ne {T y : ℝ} (ho : offOrdinate T) (hy : |y| = T)
    {z : ℂ} (hz : 0 < z.re) (hi : z.im = y) : riemannZeta z ≠ 0 := by
  by_cases hu : z.re < 1
  · intro he
    exact clear_of_off ho ⟨z,he,hz,hu⟩ (show |z.im| = T by rwa [hi])
  · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hu)

private theorem reflected_across {T y : ℝ} (ht : 0 < T) (ho : offOrdinate T) (hy : |y| = T) :
    across (logDeriv completedRiemannZeta) (-1/2) (3/2) y =
      across (logDeriv completedRiemannZeta) (1/2) (3/2) y -
      across (logDeriv completedRiemannZeta) (1/2) (3/2) (-y) := by
  let L := logDeriv completedRiemannZeta
  have hn : y ≠ 0 := abs_pos.mp (hy.symm ▸ ht)
  have hc : Continuous (fun x => L (line x y)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have he : regular (line x y) ≠ 0 := fun h => clear_of_off ho
      ⟨_, regular_zero_strip h⟩ (show |(line x y).im| = T by rwa [line_im])
    have H : (line x y).im ≠ 0 := by simpa using hn
    exact (completed_diff (fun e => by simp [e] at H) (fun e => by simp [e] at H) he).continuousAt.comp
      (f := fun t => line t y)
        (show Continuous (fun t => line t y) by unfold line; fun_prop).continuousAt
  have hflip : (∫ x : ℝ in -1/2..1/2, L (line x y)) =
      -(∫ x : ℝ in 1/2..3/2, L (line x (-y))) := by
    have e := intervalIntegral.integral_comp_sub_left (a := (1/2:ℝ)) (b := 3/2)
      (fun x => L (line x y)) 1
    rw [show (1:ℝ)-3/2 = -1/2 by norm_num,show (1:ℝ)-1/2 = 1/2 by norm_num] at e
    rw [← e, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have h : (line x (-y)).im ≠ 0 := by simpa using hn
    change L (line (1-x) y) = -L (line x (-y))
    rw [show line (1-x) y = 1 - line x (-y) by unfold line; push_cast; ring]
    exact completed_reflection (fun e => by simp [e] at h) (fun e => by simp [e] at h)
  unfold across
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1/2) (1/2))
    (hc.intervalIntegrable (1/2) (3/2)), hflip, sub_eq_neg_add]

private theorem reflected_segment (T : ℝ) :
    segment (logDeriv completedRiemannZeta) (-1/2) T =
    -segment (logDeriv completedRiemannZeta) (3/2) T := by
  have e := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun t => logDeriv completedRiemannZeta (line (3/2) t))
  rw [neg_neg] at e
  rw [Contour.segment,Contour.segment,← e,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [show line (-1/2) y = 1 - line (3/2) (-y) by unfold line; push_cast; ring]
  have h := line_re (3/2) (-y)
  exact completed_reflection (fun e => by norm_num [e] at h) (fun e => by norm_num [e] at h)

theorem zeta_diff {z : ℂ} (hn : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    DifferentiableAt ℂ (logDeriv riemannZeta) z :=
  ((analyticOn_riemannZeta z hn).deriv.differentiableAt).div
    (differentiableAt_riemannZeta hn) hz

private theorem split_integral {a b : ℝ} {l : ℝ → ℂ} (hl : Continuous l)
    (hp : ∀ x ∈ uIcc a b, 0 < (l x).re ∧ l x ≠ 1 ∧ riemannZeta (l x) ≠ 0) :
    (∫ x in a..b, logDeriv completedRiemannZeta (l x)) =
      (∫ x in a..b, logDeriv Gammaℝ (l x)) + ∫ x in a..b, logDeriv riemannZeta (l x) := by
  have hi : ContinuousOn (fun x => logDeriv Gammaℝ (l x)) (uIcc a b) := fun x hx =>
    ((gamma_diff (hp x hx).1).continuousAt.comp hl.continuousAt).continuousWithinAt
  have hj : ContinuousOn (fun x => logDeriv riemannZeta (l x)) (uIcc a b) := fun x hx =>
    ((zeta_diff (hp x hx).2.1 (hp x hx).2.2).continuousAt.comp hl.continuousAt).continuousWithinAt
  rw [← intervalIntegral.integral_add hi.intervalIntegrable hj.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  obtain ⟨h,h1,hz⟩ := hp x hx
  exact (completed_split h h1 hz).trans (by dsimp only; rw [gamma_log_deriv h])

def turn (y : ℝ) := across (logDeriv riemannZeta) (1/2) (3/2) y
def rightEdge (T : ℝ) := Contour.segment (logDeriv riemannZeta) (3/2) T

/-- Unweighted count away from ordinates, with all three zeta edges retained. -/
theorem count_identity {T : ℝ} (ht : 0 < T) (ho : offOrdinate T) :
    2 * π * ((zetaZeroCount T : ℝ) - 1) =
      arch T + (rightEdge T).re + (turn (-T)).im - (turn T).im := by
  have split (y : ℝ) (hy : |y| = T) :
      across (logDeriv completedRiemannZeta) (1/2) (3/2) y =
      across (logDeriv Gammaℝ) (1/2) (3/2) y + turn y := by
    apply split_integral (l := fun x => line x y) (by unfold line; fun_prop)
    intro x hx
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)] at hx
    have hp : 0 < (line x y).re := by rw [line_re]; linarith [hx.1]
    have hn : (line x y).im ≠ 0 := by rw [line_im]; exact abs_pos.mp (hy.symm ▸ ht)
    exact ⟨hp,fun e => by simp [e] at hn, zeta_ne ho hy hp (line_im ..)⟩
  have ver : Contour.segment (logDeriv completedRiemannZeta) (3/2) T =
      Contour.segment (logDeriv Gammaℝ) (3/2) T + rightEdge T := by
    apply split_integral (l := line (3/2)) (by unfold line; fun_prop)
    intro t _
    have h : 1 < (line (3/2) t).re := by norm_num
    exact ⟨zero_lt_one.trans h, fun e => by simp [e] at h, riemannZeta_ne_zero_of_one_lt_re h⟩
  have gamma : Contour.boundary (logDeriv Gammaℝ) (1/2) (3/2) T = 0 := by
    apply boundary_zero
    intro z hz
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)] at hz
    exact gamma_diff (by linarith [hz.1])
  rw [Contour.boundary, gamma_segment] at gamma
  have h := completed_count ht ho
  have hn : |-T| = T := by rw [abs_neg, abs_of_pos ht]
  rw [Contour.boundary, reflected_segment, reflected_across ht ho hn,
    reflected_across ht ho (abs_of_pos ht), neg_neg, ver, split _ hn, split _ (abs_of_pos ht)] at h
  have he : 2 * (π:ℂ) * I * ((zetaZeroCount T : ℂ)-1) =
      I * arch T + I * rightEdge T + turn (-T) - turn T := by
    linear_combination -h/2 + gamma
  have hh := congrArg Complex.im he
  simp only [mul_im, mul_re, sub_im, sub_re, add_im, I_re, I_im, ofReal_re, ofReal_im,
    natCast_re, natCast_im, re_ofNat, im_ofNat, one_re, one_im] at hh
  linarith

end
end Curvy.Counting
