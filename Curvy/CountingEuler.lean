module

public import Curvy.CountingRectangle
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! # A bounded branch of log zeta on the right edge -/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Contour ArithmeticFunction
noncomputable section

def coeff (n : ℕ) := (vonMangoldt n : ℂ) / (Real.log n : ℝ)
def eulerLog := LSeries coeff
def eulerBound := ∑' n, ‖LSeries.term coeff (3/2) n‖

theorem coeff_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable coeff s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n hn
  by_cases h : n = 1
  · simp [coeff,h]
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [coeff,norm_div,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg,abs_of_pos hp, div_le_iff₀ hp,one_mul]
  exact vonMangoldt_le_log

theorem euler_bound (t : ℝ) : ‖eulerLog (line (3/2) t)‖ ≤ eulerBound := by
  have ha := (coeff_summable (s := 3/2) (by norm_num)).norm
  have hb := (coeff_summable (s := line (3/2) t) (by norm_num)).norm
  exact (norm_tsum_le_tsum_norm hb).trans
    (hb.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re coeff (by simp)) ha)

theorem center_bound (t : ℝ) : ‖(riemannZeta (line (3/2) t))⁻¹‖ ≤ Real.exp eulerBound := by
  rw [← riemannZeta_eq_exp_LSeries (by norm_num : 1 < (line (3/2) t).re), ← exp_neg, norm_exp]
  apply Real.exp_le_exp.mpr
  exact (re_le_norm _).trans (by rw [norm_neg]; exact euler_bound t)

theorem euler_deriv {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt eulerLog (logDeriv riemannZeta s) s := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  have hd := LSeries_hasDerivAt ((coeff_summable (s := r) (by simpa using hr)).abscissaOfAbsConv_le.trans_lt
    (show ((r:ℂ).re : EReal) < s.re by simp [hr']))
  have hz : riemannZeta =ᶠ[𝓝 s] fun z => exp (eulerLog z) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z h
    exact (riemannZeta_eq_exp_LSeries h).symm
  rw [logDeriv_apply, (hd.cexp.congr_of_eventuallyEq hz).deriv, hz.eq_of_nhds, eulerLog,
      mul_div_cancel_left₀ _ (exp_ne_zero _)]
  exact hd

theorem right_integral (T : ℝ) :
    I * rightEdge T = eulerLog (line (3/2) T) - eulerLog (line (3/2) (-T)) := by
  unfold rightEdge Contour.segment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hd := (euler_deriv (by norm_num : 1 < (line (3/2) t).re)).comp (t:ℂ)
      (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add ((3/2:ℝ):ℂ))
    simpa only [line, Function.comp_def, one_mul,mul_comm I] using hd.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro t _
    have h : 1 < (line (3/2) t).re := by norm_num
    exact ((zeta_diff (fun e => by simp [e] at h)
      (riemannZeta_ne_zero_of_one_lt_re h)).continuousAt.comp
        (show Continuous (line (3/2)) by unfold line; fun_prop).continuousAt).continuousWithinAt

theorem right_bound (T : ℝ) : |(rightEdge T).re| ≤ 2 * eulerBound := by
  apply (abs_re_le_norm _).trans
  rw [← one_mul ‖rightEdge T‖, ← norm_I, ← norm_mul, right_integral, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (euler_bound _) (euler_bound _))

end
end Curvy.Counting
