module

public import Curvy.MoebiusRecurrence
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Absolute values lose exponential cancellation

The absolute sum at precisely the same truncation has root limsup two.
The lower bound uses the divergence of the absolute Möbius series at one.
-/

@[expose] public section
namespace Curvy.MoebiusDisk
open Complex Filter Metric Topology ArithmeticFunction SpectralSupport Disk
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Move the absolute value inside the finite sum defining arithmetic. -/
def absolute (m : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (64^m), |row n m|) / (m.factorial : ℝ)

theorem absolute_eq (m : ℕ) :
    absolute m = ∑ n ∈ Finset.range (64^m), ‖coeff (summand n) m‖ := by
  simp only [absolute, Finset.sum_div, coeff, row_eq, norm_div, norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]

theorem absolute_nonneg (m : ℕ) : 0 ≤ absolute m := by
  rw [absolute_eq]
  positivity

private theorem coeff_tail {m n : ℕ} (hn : 64^m ≤ n) :
    ‖coeff (summand n) m‖ ≤ 1 / (n : ℝ) ^ (16/15 : ℝ) := by
  have ha : AnalyticOnNhd ℂ (summand n) (closedBall 0 (1/4)) :=
    fun _ hz => summand_analytic _ (by linarith [mem_closedBall_zero_iff.mp hz])
  have h := coeff_cauchy (by norm_num) ha
    (fun _ hz => tail_term hn (mem_sphere_zero_iff_norm.mp hz).le) m
  rwa [mul_comm, mul_div_cancel_right₀ _ (by positivity)] at h

private theorem tail_summable (m : ℕ) :
    Summable (fun n => ‖coeff (summand (n+64^m)) m‖) := by
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 16/15)
  exact ((summable_nat_add_iff (64^m)).mpr hp).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => coeff_tail (Nat.le_add_left _ _))

private theorem all_coeff_bound (m : ℕ) :
    ∑' n, ‖coeff (summand n) m‖ ≤ absolute m + tailConstant := by
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 16/15)
  have hs : Summable (fun n => ‖coeff (summand n) m‖) :=
    (summable_nat_add_iff (64^m)).mp (tail_summable m)
  rw [← hs.sum_add_tsum_nat_add (64^m), absolute_eq]
  exact add_le_add le_rfl ((tail_summable m).tsum_le_tsum_of_inj
    (fun n => n+64^m) (fun _ _ => Nat.add_right_cancel) (fun _ _ => by positivity)
    (fun _ => coeff_tail (Nat.le_add_left _ _)) hp)

/-- At z = -1/2 the transformed argument is one. Summability of the
absolute coefficients there would give absolute convergence of the
Möbius series at one by interchanging nonnegative sums. -/
theorem absolute_diverges :
    ¬ Summable (fun m => absolute m * (1/2 : ℝ)^m) := by
  intro h
  let b : ℕ × ℕ → ℝ := fun p => ‖coeff (summand p.2) p.1‖ * (1/2 : ℝ)^p.1
  have hb : Summable b := by
    apply (summable_prod_of_nonneg (f := b) (fun _ => by unfold b; positivity)).mpr
    constructor
    · intro m
      have hs : Summable (fun n => ‖coeff (summand n) m‖) :=
        (summable_nat_add_iff (64^m)).mp (tail_summable m)
      exact hs.mul_right ((1/2 : ℝ)^m)
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    apply (h.add (hg.mul_left tailConstant)).of_nonneg_of_le
    · exact fun _ => tsum_nonneg fun _ => by unfold b; positivity
    intro m
    simp only [b, tsum_mul_right, ← add_mul]
    exact mul_le_mul_of_nonneg_right (all_coeff_bound m) (by positivity)
  apply not_LSeriesSummable_moebius_at_one
  apply hb.prod_symm.prod.of_norm_bounded
  intro n
  have ha : DifferentiableOn ℂ (summand n) (ball 0 1) :=
    fun z hz => (summand_analytic n (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  have ht := Complex.hasSum_taylorSeries_on_ball ha
    (show (-1/2 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
  have he : shift (-1/2) = 1 := by norm_num [shift]
  rw [show summand n (-1/2) = LSeries.term (fun k => (μ k : ℂ)) 1 n by rw [summand, he]] at ht
  apply ht.norm_le_of_bounded (hb.prod_symm.prod_factor n).hasSum
  intro m
  simp only [b, Prod.swap_prod_mk, coeff, smul_eq_mul, sub_zero, norm_mul, norm_inv,
    norm_pow, norm_div, norm_neg, norm_one, Complex.norm_ofNat]
  exact le_of_eq (by ring)

private theorem absolute_cauchy {t : ℝ} (ht : 0 < t) (hu : t < 1/2) :
    ∃ C : ℝ, ∀ m, absolute m ≤ C * t⁻¹ ^ m := by
  let s := (2-t) / (1+t)
  have hs : 1 < s := (lt_div_iff₀ (by positivity : 0 < 1+t)).mpr (by linarith)
  have hp := Real.summable_one_div_nat_rpow.mpr hs
  refine ⟨∑' n : ℕ, 1 / (n : ℝ)^s, fun m => ?_⟩
  rw [absolute_eq, inv_pow, ← div_eq_mul_inv]
  apply le_trans _ (div_le_div_of_nonneg_right
    (hp.sum_le_tsum (Finset.range (64^m)) (fun _ _ => by positivity))
    (by positivity : 0 ≤ t^m))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n _
  apply coeff_cauchy ht (fun z hz => summand_analytic _
    (by linarith [mem_closedBall_zero_iff.mp hz]))
  intro z hz
  have ht' := mem_sphere_zero_iff_norm.mp hz
  have hre : s ≤ (shift z).re := by
    simpa only [ht'] using shift_lower (by linarith : ‖z‖ < 1)
  rw [summand, LSeries.norm_term_eq, Complex.norm_intCast]
  split
  · positivity
  · rename_i hn
    have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_le_div₀ zero_le_one hμ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn1) _)
      (Real.rpow_le_rpow_of_exponent_le hn1 hre)

theorem absolute_rate : RateAtMost (fun m => (absolute m : ℂ)) 2 := by
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_between hr
  have hq0 : 0 < q := by linarith
  obtain ⟨C,hC⟩ := absolute_cauchy (inv_pos.mpr hq0)
    (by rw [← one_div, div_lt_div_iff₀ hq0 (by norm_num)]; linarith)
  filter_upwards [absorb_constant C hq0 hqr] with m hm
  rw [norm_real, Real.norm_of_nonneg (absolute_nonneg m)]
  exact (show absolute m ≤ C * q^m by simpa only [inv_inv] using hC m).trans hm

theorem absolute_spikes {q : ℝ} (hq : 0 ≤ q) (hu : q < 2) (C : ℝ) :
    ∃ᶠ m : ℕ in atTop, C * q^m < absolute m := by
  by_contra! he
  apply absolute_diverges
  have h := summable_geometric_of_lt_one (by positivity : 0 ≤ q * (1/2)) (by linarith)
  apply (h.mul_left C).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with m hm
  rw [Real.norm_of_nonneg (mul_nonneg (absolute_nonneg m) (by positivity)),
    mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- The true exponential rate with absolute values inside the sum.
Contrast with the upper bound sqrt(107/100) for the signed sum. -/
theorem absolute_limsup :
    limsup (fun m => (absolute m) ^ (m : ℝ)⁻¹) atTop = 2 := by
  have hb := absolute_rate.roots_bounded (by norm_num)
  have he : (fun m => (absolute m) ^ (m : ℝ)⁻¹) = roots (fun m => (absolute m : ℂ)) := by
    funext m
    rw [roots, norm_real, Real.norm_of_nonneg (absolute_nonneg m)]
  rw [he]
  refine le_antisymm ((rate_iff_limsup (by norm_num) hb).mp absolute_rate) ?_
  by_contra! hl
  obtain ⟨q,hq,hq2⟩ := exists_between (max_lt hl (by norm_num : (0 : ℝ) < 2))
  have hq0 := (le_max_right _ _).trans hq.le
  have h := (rate_iff_limsup hq0 hb).mpr ((le_max_left _ _).trans hq.le)
  obtain ⟨r,hr,hr2⟩ := exists_between hq2
  obtain ⟨m, hm, hm'⟩ :=
    ((absolute_spikes (hq0.trans hr.le) hr2 1).and_eventually (h r hr)).exists
  rw [one_mul] at hm
  rw [norm_real, Real.norm_of_nonneg (absolute_nonneg m)] at hm'
  exact hm.not_ge hm'

end
end Curvy.MoebiusDisk
