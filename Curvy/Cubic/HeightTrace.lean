module

public import Curvy.Cubic.HeckeCompletion
public import Curvy.EdgeEstimate

/-! # From a quadratic growth envelope to cubic trace estimates
All analytic inputs beyond the pinned library are parameters.
-/

@[expose] public section
namespace Curvy.CubicField.HeckeCompletion
open Geometry Descent Contour Complex Filter Topology Set Metric MeasureTheory MeromorphicOn
open scoped Real ContDiff
noncomputable section

variable (C : HeckeCompletion)

/-- Translate to the nonzero exterior base point before applying Jensen. -/
def scaled (w : ℂ) := (C.u.val 2)⁻¹ * C.u.val (w+2)

theorem scaled_zero : C.scaled 0 = 1 := by
  simp [scaled, show C.u.val 2 ≠ 0 from C.layers.nonzero]

theorem scaled_diff : Differentiable ℂ C.scaled :=
  (differentiable_const _).mul ((diff C.u).comp (differentiable_id.add_const 2))

def mult (p : ℂ) := analyticOrderNatAt C.u.val p

theorem finite_order (p : ℂ) : analyticOrderAt C.u.val p ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ C.u.val univ := fun z _ => (diff C.u).analyticAt z
  apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (x := 2) (mem_univ _) (mem_univ _)
  rw [analyticOrderAt_eq_zero.mpr (.inr (show C.u.val 2 ≠ 0 from C.layers.nonzero))]
  simp

theorem scaled_order (p : ℂ) : analyticOrderAt C.scaled (p-2) = ↑(C.mult p) := by
  let t : ℂ → ℂ := fun z => z+2
  have ht : Differentiable ℂ t := differentiable_id.add_const _
  have hd : deriv t (p-2) ≠ 0 := by simp [t]
  change analyticOrderAt ((fun _ => (C.u.val 2)⁻¹) * (C.u.val ∘ t)) (p-2) = _
  rw [analyticOrderAt_const_mul (((diff C.u).comp ht).analyticAt _),
    ite_eq_right (inv_ne_zero (show C.u.val 2 ≠ 0 from C.layers.nonzero)),
    analyticOrderAt_comp_of_deriv_ne_zero (ht.analyticAt _) hd,
    show t (p-2) = p by simp [t]]
  exact (Nat.cast_analyticOrderNatAt (C.finite_order p)).symm

theorem scaled_log (z : ℂ) : logDeriv C.scaled (z-2) = logDeriv C.u.val z := by
  let t : ℂ → ℂ := fun w => w+2
  have ht : Differentiable ℂ t := differentiable_id.add_const _
  change logDeriv (fun w => (C.u.val 2)⁻¹ * (C.u.val ∘ t) w) (z-2) = _
  rw [logDeriv_const_mul _ _ (inv_ne_zero (show C.u.val 2 ≠ 0 from C.layers.nonzero)),
    logDeriv_comp (diff C.u _) (ht _)]
  simp [t]

/-- Explicit extra hypothesis. No count, separation or derivative bound is assumed. -/
structure Growth (A : ℝ) : Prop where
  pos : 0 < A
  circle : ∀ T : ℝ, 2 ≤ T → ∀ z : ℂ, ‖z‖ = 12*T → ‖C.scaled z‖ ≤ Real.exp (A*T^2)

variable {C} {A T : ℝ}

private theorem near {p : ℂ} (ht : 2 ≤ T) (hp : p ∈ C.points (4*T)) :
    ‖p-2‖ ≤ 5*T := by
  obtain ⟨he,hi⟩ := C.mem_points.mp hp
  obtain ⟨hl,hu⟩ := C.strip he
  have h := norm_le_abs_re_add_abs_im (p-2)
  rw [sub_re, sub_im, re_ofNat, im_ofNat, sub_zero, abs_of_nonpos (by linarith)] at h
  linarith

def rate (A : ℝ) := A / Real.log 2

theorem Growth.rate_pos (H : C.Growth A) : 0 < rate A :=
  div_pos H.pos (Real.log_pos (by norm_num))

theorem Growth.count (H : C.Growth A) (ht : 2 ≤ T) :
    ∑ p ∈ C.points (4*T), (C.mult p : ℝ) ≤ rate A * T^2 := by
  classical
  have hp : 0 < T := by linarith
  have ha := H.pos
  have an (S : Set ℂ) : AnalyticOnNhd ℂ C.scaled S := fun z _ => C.scaled_diff.analyticAt z
  have h := AnalyticOnNhd.sum_divisor_le (c := 0) (r := 6*T) (R := 12*T)
    (by positivity) (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; linarith)
    (Real.one_le_exp (show 0 ≤ A*T^2 by positivity)) (an _) (by simp [C.scaled_zero])
    (by intro z hz; rw [mem_sphere, dist_zero_right, abs_of_pos (by positivity)] at hz
        exact H.circle T ht z hz)
  rw [C.scaled_zero, norm_one, div_one, Real.log_exp, show 12*T/(6*T) = 2 by field_simp; ring,
    show A*T^2 / Real.log 2 = rate A * T^2 by unfold rate; ring] at h
  refine le_trans ?_ h
  let S := closedBall (0 : ℂ) |6*T|
  let D := divisor C.scaled S
  let U := (C.points (4*T)).image (fun p => p-2)
  have hf : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall ..)
  have he : ∑ p ∈ C.points (4*T), (C.mult p : ℝ) = ((∑ w ∈ U, D w : ℤ) : ℝ) := by
    unfold U
    rw [Finset.sum_image (fun _ _ _ _ e => sub_left_inj.mp e), Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hmem
    have hm : p-2 ∈ S := by
      unfold S; rw [mem_closedBall, dist_zero_right]
      linarith [near ht hmem, le_abs_self (6*T)]
    unfold D
    rw [(an S).divisor_apply hm, C.scaled_order, ENat.map_natCast]
    simp
  let V := U ∪ hf.toFinset
  have hv : Function.support D ⊆ (V : Set ℂ) :=
    fun w hw => Finset.mem_union_right _ (hf.mem_toFinset.mpr hw)
  rw [he, finsum_eq_sum_of_support_subset D hv, Int.cast_le]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun w _ _ => AnalyticOnNhd.divisor_nonneg (an S) w)

theorem Growth.derivative (H : C.Growth A) (ht : 2 ≤ T) {z : ℂ} (hz : ‖z-2‖ ≤ 2*T)
    {K : ℝ} (hk : 0 ≤ K) (sep : ∀ p ∈ C.points (4*T), 1 ≤ K * ‖z-p‖) :
    ‖logDeriv C.u.val z‖ ≤ 6*(A*T^2) + rate A*T^2*K := by
  have ha := H.pos
  have hp : 0 < T := by linarith
  have hne (p) (h : p ∈ C.points (4*T)) : z ≠ p := by
    intro e
    have := sep p h
    norm_num [e] at this
  rw [← C.scaled_log]
  refine le_trans (disk_estimate_of_orders (fun p => p-2)
    (fun _ _ e => sub_left_inj.mp e) C.mult C.scaled_diff C.scaled_zero
    (by linarith : 1 ≤ T) (by positivity : 0 < A*T^2) (H.circle T ht)
    (C.points (4*T)) ?_ ?_ hz ?_) ?_
  · intro p h
    exact ⟨near ht h, by simp [scaled, (C.mem_points.mp h).1], C.scaled_order p⟩
  · intro w hw he
    have h : C.u.val (w+2) = 0 := (mul_eq_zero.mp he).resolve_left
      (inv_ne_zero (show C.u.val 2 ≠ 0 from C.layers.nonzero))
    exact ⟨w+2, C.mem_points.mpr ⟨h, by simpa using (abs_im_le_norm w).trans hw.le⟩,
      by simp⟩
  · exact fun p h e => hne p h (sub_left_inj.mp e)
  · apply add_le_add_right
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.count ht) hk)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p h
    rw [sub_sub_sub_cancel_right, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hne p h)))).mpr (sep p h)) (by positivity)

def gap (A : ℝ) := 3 * (4 * rate A + 1)
def edge (A : ℝ) := 6*A + rate A * gap A

def Safe (C : HeckeCompletion) (A T : ℝ) : Prop :=
  ∀ p ∈ C.points (4*T), 1 ≤ gap A*T^2*|T - abs p.im|

theorem Growth.safe (H : C.Growth A) {B : ℝ} (hb : 3 ≤ B) :
    ∃ T ∈ Icc B (B+1), C.Safe A T := by
  let s := C.points (4*(2*B))
  obtain ⟨T, ht, he⟩ := grid_gap_for (fun p : ℂ => |p.im|) s B
  have hs : (s.card : ℝ) ≤ rate A * (2*B)^2 := by
    refine le_trans ?_ (H.count (by linarith : 2 ≤ 2*B))
    calc
      _ = ∑ _p ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, (C.mult p : ℝ) := by
        apply Finset.sum_le_sum
        intro p h
        have hn := ((diff C.u).analyticAt p).analyticOrderAt_ne_zero.mpr (C.mem_points.mp h).1
        exact_mod_cast (show 1 ≤ C.mult p from ENat.toNat_pos hn (C.finite_order p))
  refine ⟨T,ht,fun p h => ?_⟩
  have hm : p ∈ s := C.mem_points.mpr
    ⟨(C.mem_points.mp h).1, by linarith [(C.mem_points.mp h).2, ht.2]⟩
  refine (he p hm).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ B) ht.1 2
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left hsq H.rate_pos.le, ht.1]

theorem Safe.clear (hs : C.Safe A T) (ht : 3 ≤ T) : C.clear T := by
  intro p h e
  have := hs p (C.mem_points.mpr ⟨h, by linarith⟩)
  norm_num [e] at this

private theorem in_strip {x : ℝ} (hx : x ∈ uIcc (-1/2 : ℝ) (3/2)) :
    |x-1/2| ≤ 1 := by
  rw [uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 3/2)] at hx
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

private theorem line_bound {x y : ℝ} (hx : |x-1/2| ≤ 1) :
    ‖Contour.line x y - 2‖ ≤ 3 + |y| := by
  have h := norm_le_abs_re_add_abs_im (Contour.line x y - 2)
  simp only [sub_re, sub_im, line_re, line_im, re_ofNat, im_ofNat, sub_zero] at h
  rw [abs_le] at hx
  exact h.trans (add_le_add_left (show |x-2| ≤ 3 from abs_le.mpr (by constructor <;> linarith)) _)

theorem Growth.horizontal (H : C.Growth A) (ht : 3 ≤ T) (hs : C.Safe A T)
    (y : ℝ) (hy : |y| = T) (x : ℝ) (hx : x ∈ uIcc (-1/2 : ℝ) (3/2)) :
    ‖logDeriv C.u.val (Contour.line x y)‖ ≤ edge A * |y|^4 := by
  have ha := H.pos
  have hr := H.rate_pos
  have hg : 0 < gap A := by unfold gap; positivity
  have hz : ‖Contour.line x y - 2‖ ≤ 2*T := (line_bound (in_strip hx)).trans (by linarith)
  rw [hy]
  refine (H.derivative (by linarith) hz (by positivity : 0 ≤ gap A*T^2) ?_).trans ?_
  · intro p h
    refine (hs p h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hy]
    exact (abs_abs_sub_abs_le_abs_sub y p.im).trans
      (by simpa using abs_im_le_norm (Contour.line x y - p))
  · unfold edge
    have hp : T^2 ≤ T^4 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_left hp ha.le]

variable {g : ℝ → ℂ}

theorem Growth.vertical_integrable (H : C.Growth A)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {x : ℝ}
    (hx : x = -1/2 ∨ x = 3/2) :
    Integrable (fun y => logDeriv C.u.val (Contour.line x y) * test g (Contour.line x y)) := by
  obtain ⟨f,hf⟩ := vertical_schwartz hg hc x
  have dist (y : ℝ) (p : ℂ) (h : C.u.val p = 0) : 1 ≤ 2 * ‖Contour.line x y - p‖ := by
    have h1 := abs_re_le_norm (Contour.line x y - p)
    rw [sub_re, line_re, abs_le] at h1
    obtain ⟨hl,hu⟩ := C.strip h
    rcases hx with rfl|rfl <;> linarith
  have cont : Continuous (fun y => logDeriv C.u.val (Contour.line x y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hn : C.u.val (Contour.line x y) ≠ 0 := by
      intro h
      have := dist y _ h
      norm_num at this
    have ha := (diff C.u).analyticAt (Contour.line x y)
    exact (ha.deriv.continuousAt.div ha.continuousAt hn).comp
      (show ContinuousAt (Contour.line x) y by unfold Contour.line; fun_prop)
  have h₀ := (show Integrable (⇑f) from f.integrable).norm.const_mul (9 : ℝ)
  have h₂ := f.integrable_pow_mul (volume : Measure ℝ) 2
  simp only [hf]
  apply ((h₀.add h₂).const_mul (2*(6*A + rate A*2))).mono'
    (cont.mul f.continuous).aestronglyMeasurable
  filter_upwards with y
  have hn := abs_nonneg y
  have hl := line_bound (y := y) (x := x) (by rcases hx with rfl|rfl <;> norm_num)
  have hd := H.derivative (T := 3+|y|) (by linarith) (hl.trans (by linarith))
    (by norm_num : (0:ℝ) ≤ 2) (fun p h => dist y p (C.mem_points.mp h).1)
  rw [Pi.mul_apply, norm_mul]
  have ha := H.pos
  have hr := H.rate_pos
  have hh : (3+|y|)^2 ≤ 2*(9+|y|^2) := by nlinarith [sq_nonneg (3-|y|)]
  refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ 6*A+rate A*2 by positivity)) (norm_nonneg (f y))]

/-- Zero off the divisor, so the sum can be indexed by the entire plane. -/
def weight (C : HeckeCompletion) (g : ℝ → ℂ) (z : ℂ) :=
  (C.mult z : ℂ) * test g z

private theorem Growth.shell (H : C.Growth A) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (ht : 2 ≤ T) (s : Finset ℂ)
    (hs : ∀ p ∈ s, C.u.val p = 0 ∧ T < |p.im| ∧ |p.im| ≤ 2*T) :
    ∑ p ∈ s, ‖C.weight g p‖ ≤ rate A * StripDecay.constant g 3 / T := by
  have hp : 0 < T := by linarith
  have hk := StripDecay.constant_nonneg g 3
  have sub : s ⊆ C.points (4*T) := fun p h =>
    C.mem_points.mpr ⟨(hs p h).1, by linarith [(hs p h).2.2]⟩
  calc
    _ ≤ ∑ p ∈ s, (C.mult p : ℝ) * (StripDecay.constant g 3 / T^3) := by
      apply Finset.sum_le_sum
      intro p h
      obtain ⟨hl,hu⟩ := C.strip (hs p h).1
      rw [weight, norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity : 0 < T^3), mul_comm]
      have hd := test_decay hg hc 3
        (show |p.re-1/2| ≤ 1 by rw [abs_le]; constructor <;> linarith) p.im
      rw [show Contour.line p.re p.im = p from re_add_im p] at hd
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (hs p h).2.1.le 3)
        (norm_nonneg _)).trans hd
    _ = (∑ p ∈ s, (C.mult p : ℝ)) * (StripDecay.constant g 3 / T^3) :=
      (Finset.sum_mul ..).symm
    _ ≤ rate A*T^2 * (StripDecay.constant g 3 / T^3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans (H.count ht)
    _ = _ := by field_simp

theorem Growth.tail (H : C.Growth A) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (ht : 2 ≤ T) (s : Finset ℂ)
    (hs : ∀ p ∈ s, p ∉ C.points T) :
    ∑ p ∈ s, ‖C.weight g p‖ ≤ 2 * rate A * StripDecay.constant g 3 / T := by
  classical
  let u := s.filter (fun p => C.u.val p = 0)
  have he : ∑ p ∈ s, ‖C.weight g p‖ = ∑ p ∈ u, ‖C.weight g p‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p h hn
    have hm : C.mult p = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.mpr ⟨h, apply_eq_zero_of_analyticOrderNatAt_ne_zero h0⟩)
    simp [weight, hm]
  rw [he]
  have hu : ∀ p ∈ u, C.u.val p = 0 ∧ T < |p.im| := by
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact ⟨h2,lt_of_not_ge fun e => hs p h1 (C.mem_points.mpr ⟨h2,e⟩)⟩
  clear_value u
  clear s hs he
  obtain ⟨B,hb⟩ := (u.finite_toSet.image (fun p => |p.im|)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have hm : ∀ p ∈ u, |p.im| ≤ 2^n*T := fun p h =>
    (hb (Set.mem_image_of_mem _ h)).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  clear hb hn
  induction n generalizing u T with
  | zero =>
    have he : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p h =>
      (hu p h).2.not_ge (by simpa using hm p h)
    rw [he, Finset.sum_empty]
    have := H.rate_pos
    have := StripDecay.constant_nonneg g 3
    have : 0 < T := by linarith
    positivity
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not u (fun p => |p.im| ≤ 2*T)]
    have h1 := H.shell hg hc ht (u.filter fun p => |p.im| ≤ 2*T) (by
      intro p h
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
      exact ⟨(hu p h).1,(hu p h).2,h'⟩)
    have h2 := ih (T := 2*T) (by linarith) (u.filter fun p => ¬ |p.im| ≤ 2*T)
      (by intro p h
          obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
          exact ⟨(hu p h).1, lt_of_not_ge h'⟩)
      (by intro p h
          rw [← mul_assoc, ← pow_succ]
          exact hm p (Finset.mem_filter.mp h).1)
    have : 0 < T := by linarith
    exact (add_le_add h1 h2).trans_eq (by field_simp; ring)

theorem Growth.absolute (H : C.Growth A) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Summable (fun p : ℂ => ‖C.weight g p‖) := by
  classical
  apply summable_of_sum_le (c := (∑ p ∈ C.points 2, ‖C.weight g p‖) +
    2 * rate A * StripDecay.constant g 3 / 2) (fun _ => norm_nonneg _)
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun p => p ∈ C.points 2)]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ => norm_nonneg _)
  · exact H.tail hg hc le_rfl _ fun _ h => (Finset.mem_filter.mp h).2

def probe (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : E :=
  ⟨test g, Contour.entire hg.continuous hc⟩

theorem window_sum (C : HeckeCompletion) (D : Levels) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (R : ℝ) :
    C.window D R (heckeDescend D (probe hg hc)) = ∑ p ∈ C.points R, C.weight g p := by
  unfold window
  simp_rw [C.trace]
  rfl

theorem Growth.truncation (H : C.Growth A) (D : Levels)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (ht : 2 ≤ T) :
    ‖(∑' p, C.weight g p) - C.window D T (heckeDescend D (probe hg hc))‖ ≤
      2 * rate A * StripDecay.constant g 3 / T := by
  classical
  rw [window_sum]
  have h := (H.absolute hg hc).of_norm.hasSum
  apply le_of_tendsto ((h.sub_const (∑ p ∈ C.points T, C.weight g p)).norm)
  filter_upwards [eventually_ge_atTop (C.points T)] with s hs
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (H.tail hg hc ht _ fun _ hp => (Finset.mem_sdiff.mp hp).2)

theorem Growth.window_limit (H : C.Growth A) (D : Levels)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Tendsto (fun R => C.window D R (heckeDescend D (probe hg hc))) atTop
      (𝓝 (∑' p, C.weight g p)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_const_nhds (x := 2 * rate A * StripDecay.constant g 3)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 2] with R hr
  rw [norm_sub_rev]
  exact H.truncation D hg hc hr

theorem Growth.rectangles (H : C.Growth A) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ n, 3 ≤ r n ∧ C.Safe A (r n) := by
  choose r hr hs using fun n : ℕ => H.safe (B := n+3) (by simp)
  refine ⟨r, ?_, fun n => ⟨by linarith [(hr n).1, Nat.cast_nonneg (α := ℝ) n], hs n⟩⟩
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
  exact fun n => by linarith [(hr n).1]

/-- Both vertical integrals are ordinary absolutely integrable signals.
The test may be complex and need not be even. -/
theorem Growth.infinite_trace (H : C.Growth A) (D : Levels)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    I * vertical (fun z => heckeRightSignal D z * test g z) (3/2) -
      I * vertical (fun z => heckeLeftSignal D z * test g z) (-1/2) =
      2 * π * I * ∑' p, C.weight g p := by
  obtain ⟨r,hr,hs⟩ := H.rectangles
  have ha := H.pos
  have hk := H.rate_pos
  have he : 0 ≤ edge A := by unfold edge gap; positivity
  have hv := boundary_limit (L := logDeriv C.u.val) hg hc
    (H.vertical_integrable hg hc (.inl rfl)) (H.vertical_integrable hg hc (.inr rfl))
    (fun _ => in_strip) he hr (k := 4)
    (Eventually.of_forall fun n => H.horizontal (hs n).1 (hs n).2)
  have hw := ((H.window_limit D hg hc).comp hr).const_mul (2 * (π : ℂ) * I)
  have eq := tendsto_nhds_unique hv (hw.congr' (Eventually.of_forall fun n =>
    (C.finite_trace D (by linarith [(hs n).1] : 0 < r n)
      ((hs n).2.clear (hs n).1) (probe hg hc)).symm))
  unfold vertical at *
  simpa only [C.right_signal D (s := Contour.line (3/2) _) (by norm_num),
    C.left_signal D (s := Contour.line (-1/2) _) (by norm_num)] using eq


theorem Growth.across_error (H : C.Growth A) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (ht : 3 ≤ T) (hs : C.Safe A T)
    {y : ℝ} (hy : |y| = T) :
    ‖across (fun z => logDeriv C.u.val z * test g z) (-1/2) (3/2) y‖ ≤
      edge A * StripDecay.constant g 5 / T * 2 := by
  have ha := H.pos
  have hk := H.rate_pos
  have he : 0 ≤ edge A := by unfold edge gap; positivity
  have hh := across_bound (L := logDeriv C.u.val) hg hc he (fun _ => in_strip)
    (by linarith : 0 < |y|) (H.horizontal ht hs y hy)
  rw [hy, show |(3:ℝ)/2 - -1/2| = 2 by norm_num] at hh
  exact hh

/-- A bound only outside a disk for the original unnormalized completion suffices. -/
theorem growth_of_exterior_size {R : ℝ}
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖C.u.val z‖ ≤ Real.exp (‖z‖^2)) :
    ∃ A : ℝ, C.Growth A := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (diff C.u).continuous.continuousOn
  let b := ‖(C.u.val 2)⁻¹‖
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨b + |B| + 169, by positivity, ?_⟩
  intro T ht z hz
  have hn : ‖z+2‖ ≤ 13*T := by
    have hh := norm_add_le z (2:ℂ)
    rw [hz, norm_ofNat] at hh
    linarith
  have hu : ‖C.u.val (z+2)‖ ≤ Real.exp (|B| + (13*T)^2) := by
    rcases le_total R ‖z+2‖ with he|he
    · exact (h _ he).trans (Real.exp_le_exp.mpr
        ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (le_add_of_nonneg_left (abs_nonneg _))))
    · have hm := hB (z+2) (by simpa [mem_closedBall] using he)
      linarith [le_abs_self B, Real.add_one_le_exp (|B|+(13*T)^2), sq_nonneg (13*T)]
  rw [scaled, norm_mul]
  have he : b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  refine (mul_le_mul he hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht2 : 1 ≤ T^2 := by nlinarith
  linarith [le_mul_of_one_le_right (add_nonneg hb (abs_nonneg B)) ht2]

theorem infinite_trace_of_exterior_size {R : ℝ}
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖C.u.val z‖ ≤ Real.exp (‖z‖^2))
    (D : Levels) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    I * vertical (fun z => heckeRightSignal D z * test g z) (3/2) -
      I * vertical (fun z => heckeLeftSignal D z * test g z) (-1/2) =
      2 * π * I * ∑' p, C.weight g p := by
  obtain ⟨_,H⟩ := growth_of_exterior_size h
  exact H.infinite_trace D hg hc

end
end Curvy.CubicField.HeckeCompletion
