module

public import Curvy.WindowGrowth
public import Curvy.ThetaHeight
public import Curvy.DiskContinuation

/-! # A single Taylor germ on the arithmetic side

Use the Möbius series only where it converges absolutely. The disk
coordinate sends zero to 2, and the open unit disk to Re(s) > 1/2.
An analytic extension of the germ there detects all right-hand zeros.
-/

@[expose] public section
namespace Curvy.MoebiusDisk
open Complex Filter Metric Topology ArithmeticFunction SpectralSupport Disk
open scoped ArithmeticFunction.Moebius
noncomputable section

def shift (z : ℂ) := (2 + z) / (1 - z)

theorem denom_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  rintro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

theorem shift_analytic {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ shift z :=
  (analyticAt_const.fun_add analyticAt_id).fun_div
    (analyticAt_const.fun_sub analyticAt_id) (denom_ne hz)

private theorem shift_re_mul {z : ℂ} (hz : ‖z‖ < 1) :
    (shift z).re * normSq (1-z) = 2 - z.re - ‖z‖ ^ 2 := by
  rw [shift, div_re, ← add_div, div_mul_cancel₀ _ (normSq_pos.mpr (denom_ne hz)).ne',
    Complex.sq_norm, normSq_apply]
  simp
  ring

private theorem denom_sq (z : ℂ) : normSq (1-z) = 1 - 2 * z.re + ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, normSq_apply]
  simp
  ring

theorem shift_half_plane {z : ℂ} (hz : ‖z‖ < 1) : 1/2 < (shift z).re := by
  apply lt_of_mul_lt_mul_right _ (normSq_nonneg (1-z))
  rw [shift_re_mul hz, denom_sq]
  nlinarith [norm_nonneg z]

theorem shift_lower {z : ℂ} (hz : ‖z‖ < 1) :
    (2 - ‖z‖) / (1 + ‖z‖) ≤ (shift z).re := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (normSq_pos.mpr (denom_ne hz))
  rw [mul_right_comm (shift z).re, shift_re_mul hz, denom_sq]
  have h : 0 ≤ ‖z‖ + z.re := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.le) h]

theorem shift_quarter_disk {z : ℂ} (hz : ‖z‖ ≤ 1/4) : 7/5 ≤ (shift z).re := by
  apply le_trans _ (shift_lower (by linarith : ‖z‖ < 1))
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem shift_onto {s : ℂ} (hs : 1/2 < s.re) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ shift z = s := by
  have h1 : s+1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at he
    linarith
  refine ⟨(s-2)/(s+1), ?_, ?_⟩
  · rw [norm_div, div_lt_one (norm_pos_iff.mpr h1)]
    have he : ‖s-2‖ ^ 2 < ‖s+1‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im,
        re_ofNat, im_ofNat]
      nlinarith
    nlinarith [norm_nonneg (s-2), norm_nonneg (s+1)]
  · have hd : 1 - (s-2)/(s+1) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff h1]
      intro he
      have hr := congrArg Complex.re he
      simp at hr
      linarith
    rw [shift, div_eq_iff hd]
    field_simp
    ring

/-- Remove the pole of ζ at 1 using its residue. -/
def regular (s : ℂ) : ℂ := if s = 1 then 1 else (s-1) * riemannZeta s

theorem regular_analytic (s : ℂ) : AnalyticAt ℂ regular s := by
  have away (w : ℂ) (hw : w ≠ 1) : AnalyticAt ℂ regular w := by
    apply ((analyticAt_id.fun_sub (analyticAt_const (v := (1 : ℂ)))).fun_mul (analyticOn_riemannZeta w hw)).congr
    filter_upwards [continuousAt_id.eventually_ne hw] with x hx
    simp [regular, show x ≠ 1 from hx]
  by_cases hs : s = 1
  · subst s
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (away w hw).differentiableAt
    · apply continuousAt_iff_punctured_nhds.mpr
      rw [show regular 1 = 1 by simp [regular]]
      apply riemannZeta_residue_one.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [regular, show w ≠ 1 from hw]
  exact away s hs

theorem regular_ne {s : ℂ} (hs : 1 ≤ s.re) : regular s ≠ 0 := by
  unfold regular
  split
  · exact one_ne_zero
  · rename_i hn
    exact mul_ne_zero (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_le_re hs)

def germ (z : ℂ) : ℂ := LSeries (fun n => (μ n : ℂ)) (shift z)

/-- This quotient agrees with the arithmetic series near zero.
Its totalized values at potential poles play no role. -/
def quotient (z : ℂ) : ℂ := (shift z - 1) / regular (shift z)

theorem quotient_analytic {z : ℂ} (hz : ‖z‖ < 1) (hne : regular (shift z) ≠ 0) :
    AnalyticAt ℂ quotient z :=
  ((shift_analytic hz).fun_sub analyticAt_const).fun_div
    ((regular_analytic _).comp (shift_analytic hz)) hne

theorem germ_identity {z : ℂ} (hz : 1 < (shift z).re) :
    regular (shift z) * germ z = shift z - 1 := by
  have h := LSeries_one_mul_Lseries_moebius hz
  rw [LSeries_one_eq_riemannZeta hz] at h
  have hn : shift z ≠ 1 := fun e => by simp [e] at hz
  rw [regular, ite_eq_right hn, germ, mul_assoc, h, mul_one]

theorem germ_eq {z : ℂ} (hz : 1 < (shift z).re) : germ z = quotient z := by
  rw [quotient, eq_div_iff (regular_ne hz.le), mul_comm, germ_identity hz]

theorem near_zero : ∀ᶠ z in 𝓝 (0 : ℂ), 1 < (shift z).re := by
  exact (continuous_re.continuousAt.comp (shift_analytic (z := 0) (by simp)).continuousAt).eventually
    (lt_mem_nhds (by norm_num [shift] : 1 < (shift 0).re))

theorem germ_analytic {z : ℂ} (h : ‖z‖ < 1) (hz : 1 < (shift z).re) :
    AnalyticAt ℂ germ z := by
  apply (quotient_analytic h (regular_ne hz.le)).congr
  filter_upwards [(continuous_re.continuousAt.comp (shift_analytic h).continuousAt).eventually (lt_mem_nhds hz)] with w hw
  exact (germ_eq hw).symm

/-- Use the identity theorem on a product, so no division at a putative
zero and no connectedness assumption on a punctured zero set are needed. -/
theorem extension_identity {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (he : g =ᶠ[𝓝 0] germ) :
    Set.EqOn (fun z => regular (shift z) * g z) (fun z => shift z - 1) (ball 0 r) := by
  have hs : AnalyticOnNhd ℂ shift (ball 0 r) :=
    fun z hz => shift_analytic ((mem_ball_zero_iff.mp hz).trans_le hr1)
  have ha : AnalyticOnNhd ℂ (fun z => regular (shift z) * g z) (ball 0 r) :=
    fun z hz => ((regular_analytic _).comp (hs z hz)).fun_mul (hg z hz)
  have hb : AnalyticOnNhd ℂ (fun z => shift z - 1) (ball 0 r) :=
    fun z hz => (hs z hz).fun_sub analyticAt_const
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected
    (mem_ball_self hr)
  filter_upwards [he, near_zero] with z hz hs'
  rw [hz, germ_identity hs']

/-- The two distances have a squared difference linear in the displacement
from the critical line. -/
theorem distance_gap (s : ℂ) : ‖s+1‖^2 - ‖s-2‖^2 = 6 * (s.re - 1/2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im,
    re_ofNat, im_ofNat]
  ring

theorem distance_le_iff (s : ℂ) : ‖s+1‖ ≤ ‖s-2‖ ↔ s.re ≤ 1/2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith [distance_gap s]

private theorem in_disk_iff {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z‖ < q⁻¹ ↔ q * ‖shift z - 2‖ < ‖shift z + 1‖ := by
  have hp : 0 < ‖shift z + 1‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hr := congrArg Complex.re he
    rw [add_re, one_re, zero_re] at hr
    linarith [shift_half_plane hz]
  have he : shift z - 2 = z * (shift z + 1) := by
    have hd := denom_ne hz
    unfold shift
    field_simp
    ring
  rw [he, norm_mul, ← mul_assoc, ← mul_lt_mul_iff_right₀ hq (b := ‖z‖),
    mul_inv_cancel₀ hq.ne']
  exact (mul_lt_mul_iff_left₀ hp (c := 1)).symm.trans (by rw [one_mul])

/-- For every comparison rate at least one, the growth bound is exactly
the exclusion of strip zeros from a disk (a half-plane at q = 1). -/
theorem germ_rate_iff_distances {q : ℝ} (hq : 1 ≤ q) :
    RateAtMost (coeff germ) q ↔
      ∀ p : Geometry.Point, ‖p.val+1‖ ≤ q * ‖p.val-2‖ := by
  have hg : AnalyticAt ℂ germ 0 := germ_analytic (by simp) (by norm_num [shift])
  have hq0 := zero_lt_one.trans_le hq
  have hinv := inv_le_one_of_one_le₀ hq
  rw [rate_iff_extension hq0 hg]
  constructor
  · rintro ⟨g, ha, he⟩ p
    by_contra! h
    have hright : 1/2 < p.val.re := by
      by_contra! hl
      exact h.not_ge (((distance_le_iff _).mpr hl).trans
        (le_mul_of_one_le_left (norm_nonneg _) hq))
    obtain ⟨z,hz,hp⟩ := shift_onto hright
    have hzq := (in_disk_iff hq0 hz).mpr (by rwa [hp])
    have hj := extension_identity (inv_pos.mpr hq0) hinv ha he (mem_ball_zero_iff.mpr hzq)
    change regular (shift z) * g z = shift z - 1 at hj
    obtain ⟨hzero,_,hlt⟩ := (Geometry.point_iff _).mp p.property
    have hn : p.val ≠ 1 := fun e => hlt.ne (by simp [e])
    rw [hp, regular, ite_eq_right hn, hzero, mul_zero, zero_mul] at hj
    exact hn (sub_eq_zero.mp hj.symm)
  · intro h
    refine ⟨quotient, ?_, (near_zero.mono (fun z hz => (germ_eq hz).symm))⟩
    intro z hz
    have hzq := mem_ball_zero_iff.mp hz
    have h1 := hzq.trans_le hinv
    apply quotient_analytic h1
    by_cases hs : 1 ≤ (shift z).re
    · exact regular_ne hs
    have hlo := shift_half_plane h1
    have hn : shift z ≠ 1 := fun e => hs (by simp [e])
    rw [regular, ite_eq_right hn]
    refine mul_ne_zero (sub_ne_zero.mpr hn) fun he => ?_
    exact ((in_disk_iff hq0 h1).mp hzq).not_ge
      (h ⟨shift z, (Geometry.point_iff _).mpr ⟨he, by linarith, lt_of_not_ge hs⟩⟩)

theorem rh_iff_germ_rate :
    RiemannHypothesis ↔ RateAtMost (coeff germ) 1 := by
  let D : Descent.Levels := fun _ => 0
  rw [germ_rate_iff_distances le_rfl, Descent.rh_iff_spectrum D]
  simp only [one_mul, distance_le_iff]
  constructor
  · intro h p
    exact (h ((Descent.spectrumEquiv D).symm p)).le
  · intro h z
    let p := Descent.spectrumEquiv D z
    have hf : (1-p.val).re ≤ 1/2 := h (Geometry.flip p)
    rw [sub_re, one_re] at hf
    change p.val.re = 1/2
    linarith [h p]

/-- A zero above the indicated height cannot violate the rate-q test.
This estimate uses only the open critical strip. -/
theorem high_zero_bound (p : Geometry.Point) {q : ℝ} (hq : 1 ≤ q)
    (hh : 3 ≤ (q^2 - 1) * (1 + p.val.im^2)) :
    ‖p.val+1‖ ≤ q * ‖p.val-2‖ := by
  have hu := ((Geometry.point_iff _).mp p.property).2.2
  have hd : 1 + p.val.im^2 ≤ ‖p.val-2‖^2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofNat, im_ofNat]
    nlinarith
  have he := hh.trans (mul_le_mul_of_nonneg_left hd (by nlinarith : 0 ≤ q^2-1))
  have hq0 := zero_lt_one.trans_le hq
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  linarith [distance_gap p.val]

/-- At fixed q > 1 one finite height window suffices. The window
must grow without bound as the comparison rate approaches one. -/
theorem germ_rate_iff_window {q : ℝ} (hq : 1 ≤ q) {N : ℕ}
    (hN : 3 ≤ (q^2 - 1) * (1 + (N : ℝ)^2)) :
    RateAtMost (coeff germ) q ↔
      ∀ p ∈ Geometry.heightWindow N, ‖p.val+1‖ ≤ q * ‖p.val-2‖ := by
  rw [germ_rate_iff_distances hq]
  refine ⟨fun h p _ => h p, fun h p => ?_⟩
  by_cases hp : |p.val.im| ≤ (N : ℝ)
  · exact h p (Finset.mem_map.mpr ⟨Geometry.toZero p, ZeroTail.mem_below.mpr hp,
      Geometry.toZero.symm_apply_apply p⟩)
  apply high_zero_bound p hq
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg N) (le_of_not_ge hp) 2
  rw [sq_abs] at hs
  exact hN.trans (mul_le_mul_of_nonneg_left (by linarith) (by nlinarith : 0 ≤ q^2-1))

/-- Explicit unconditional growth rate from the theta integral.
The square of the comparison base is 1.07. -/
theorem germ_rate_explicit : RateAtMost (coeff germ) (Real.sqrt (107/100)) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 107/100)
  have hq : 1 ≤ Real.sqrt (107/100) := by
    nlinarith [Real.sqrt_nonneg (107/100)]
  apply (germ_rate_iff_distances hq).mpr
  intro p
  apply high_zero_bound p hq
  rw [hs]
  linarith [Geometry.height_sq_gt p]

end
end Curvy.MoebiusDisk
