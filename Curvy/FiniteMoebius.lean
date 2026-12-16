module

public import Curvy.MoebiusDisk

/-! # A finite arithmetic sum at each order

On the circle of radius 1/4 the shifted real part is at least 7/5.
Past 64^m the factor n^(-1/3) pays the full Cauchy loss 4^m.
The summable remainder n^(-16/15) is independent of m.
-/

@[expose] public section
namespace Curvy.MoebiusDisk
open Complex Filter Metric Topology ArithmeticFunction SpectralSupport Disk
open scoped ArithmeticFunction.Moebius
noncomputable section

def summand (n : ℕ) (z : ℂ) : ℂ := LSeries.term (fun k => (μ k : ℂ)) (shift z) n

/-- The n = 0 summand is zero by the definition of LSeries.term. -/
def truncation (K : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.range K, summand n z

/-- One finite Dirichlet polynomial per Taylor order. -/
def finiteCoeff (m : ℕ) : ℂ := coeff (truncation (64^m)) m

theorem summand_analytic (n : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    AnalyticAt ℂ (summand n) z := by
  have hd : Differentiable ℂ (fun w => LSeries.term (fun k => (μ k : ℂ)) w n) :=
    fun w => (LSeries.hasDerivAt_term _ _ w).differentiableAt
  exact (hd.analyticAt _).comp (shift_analytic h)

theorem truncation_analytic (K : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    AnalyticAt ℂ (truncation K) z :=
  (Finset.range K).analyticAt_fun_sum (f := summand) fun n _ => summand_analytic n h

theorem tail_term {m n : ℕ} (hn : 64^m ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    ‖summand n z‖ ≤ (1/4 : ℝ)^m * (1 / (n : ℝ) ^ (16/15 : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow m 64 (by decide)) hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 := zero_lt_one.trans_le hn'
  have hpow : (4 : ℝ)^m ≤ (n : ℝ) ^ (1/3 : ℝ) := by
    have h : ((4 : ℝ)^m)^3 ≤ n := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, show (4 : ℝ)^3 = 64 by norm_num]
      exact_mod_cast hn
    have hr := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ ((3 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at hr
    simpa using hr
  have he : (4 : ℝ)^m * (n : ℝ) ^ (16/15 : ℝ) ≤ (n : ℝ) ^ (shift z).re := by
    apply (mul_le_mul_of_nonneg_right hpow (by positivity :
      0 ≤ (n : ℝ) ^ (16/15 : ℝ))).trans
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith [shift_quarter_disk hz])
  rw [summand, LSeries.norm_term_eq, ite_eq_right (by omega : n ≠ 0), Complex.norm_intCast]
  have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  apply (div_le_div_of_nonneg_right hμ (by positivity : 0 ≤ (n : ℝ) ^ (shift z).re)).trans
  apply (one_div_le_one_div_of_le (by positivity) he).trans
  simp [one_div, inv_pow, mul_comm]

/-- Fixed finite majorant. Only its finiteness is used. -/
def tailConstant : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (16/15 : ℝ)

theorem truncation_error (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    ‖germ z - truncation (64^m) z‖ ≤ (1/4 : ℝ)^m * tailConstant := by
  have hs : Summable (fun n => summand n z) :=
    LSeriesSummable_moebius_iff.mpr (by linarith [shift_quarter_disk hz] : 1 < (shift z).re)
  have ht := (summable_nat_add_iff (64^m)).mpr hs
  have he : truncation (64^m) z + ∑' n, summand (n+64^m) z = germ z :=
    hs.sum_add_tsum_nat_add _
  rw [← he, add_sub_cancel_left]
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 16/15)
  rw [tailConstant, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ht.norm).trans
    (ht.norm.tsum_le_tsum_of_inj (fun n => n+64^m) (fun _ _ => Nat.add_right_cancel)
      (fun _ _ => by positivity) (fun n => tail_term (Nat.le_add_left _ _) hz)
      (hp.mul_left _))

/-- The order-dependent truncation incurs only bounded additive error
in the coefficient. This estimate uses no zero-location hypothesis. -/
theorem finite_coeff_error (m : ℕ) :
    ‖coeff germ m - finiteCoeff m‖ ≤ tailConstant := by
  have hg : AnalyticOnNhd ℂ germ (closedBall 0 (1/4)) := by
    intro z hz
    have h := mem_closedBall_zero_iff.mp hz
    exact germ_analytic (by linarith) (by linarith [shift_quarter_disk h])
  have ht : AnalyticOnNhd ℂ (truncation (64^m)) (closedBall 0 (1/4)) :=
    fun z hz => truncation_analytic _ (by linarith [mem_closedBall_zero_iff.mp hz])
  have hz : (0 : ℂ) ∈ closedBall 0 (1/4) := mem_closedBall_self (by norm_num)
  have hd : AnalyticOnNhd ℂ (germ - truncation (64^m)) (closedBall 0 (1/4)) :=
    fun z h => (hg z h).sub (ht z h)
  have he := coeff_cauchy (by norm_num) hd
    (fun z hz => truncation_error m (mem_sphere_zero_iff_norm.mp hz).le) m
  rw [coeff, iteratedDeriv_sub (hg 0 hz).contDiffAt (ht 0 hz).contDiffAt,
    sub_div, mul_comm, mul_div_cancel_right₀ _ (by positivity)] at he
  exact he

theorem finite_rate_iff {R : ℝ} (hR : 1 ≤ R) :
    RateAtMost finiteCoeff R ↔ RateAtMost (coeff germ) R := by
  constructor
  · intro h
    exact h.of_bounded_error hR finite_coeff_error
  · intro h
    exact h.of_bounded_error (C := tailConstant) hR fun n => by
      rw [norm_sub_rev]
      exact finite_coeff_error n

theorem finite_rate_explicit : RateAtMost finiteCoeff (Real.sqrt (107/100)) := by
  have hq : 1 ≤ Real.sqrt (107/100) := by
    nlinarith [Real.sqrt_nonneg (107/100), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 107/100)]
  exact (finite_rate_iff hq).mpr germ_rate_explicit

theorem finite_limsup_bound :
    limsup (roots finiteCoeff) atTop ≤ Real.sqrt (107/100) :=
  (rate_iff_limsup (Real.sqrt_nonneg _)
    (finite_rate_explicit.roots_bounded (Real.sqrt_nonneg _))).mp finite_rate_explicit

theorem rh_iff_finite_rate :
    RiemannHypothesis ↔ RateAtMost finiteCoeff 1 :=
  rh_iff_germ_rate.trans (finite_rate_iff le_rfl).symm

theorem rh_iff_finite_limsup :
    RiemannHypothesis ↔ limsup (roots finiteCoeff) atTop ≤ 1 := by
  exact rh_iff_finite_rate.trans (rate_iff_limsup zero_le_one
    (finite_rate_explicit.roots_bounded (Real.sqrt_nonneg _)))

/-- A direct interface to all the graded trace windows. -/
theorem finite_iff_window_growth :
    RateAtMost finiteCoeff 1 ↔ ∀ N, RateAtMost (Geometry.windowTrace N) 1 :=
  rh_iff_finite_rate.symm.trans Geometry.rh_iff_subexponential

end
end Curvy.MoebiusDisk
