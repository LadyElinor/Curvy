module

public import Curvy.FiniteMoebius

/-! # A real recurrence for the finite arithmetic test

The rows are unnormalized derivatives. Dividing by the factorial once
after summation gives the coefficient, with no complex arithmetic in
the definition of the test.
-/

@[expose] public section
namespace Curvy.MoebiusDisk
open Complex Filter Metric Topology ArithmeticFunction SpectralSupport Disk
open scoped ArithmeticFunction.Moebius
noncomputable section

def row (n : ℕ) : ℕ → ℝ
  | 0 => (μ n : ℝ) / (n : ℝ)^2
  | 1 => -(3 * Real.log n) * row n 0
  | k+2 => (2 * ((k : ℝ)+1) - 3 * Real.log n) * row n (k+1) -
      ((k : ℝ)+1) * k * row n k

/-- The term at n = 0 vanishes, including at order zero. -/
def arithmetic (m : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (64^m), row n m) / (m.factorial : ℝ)

private def mulOneSub (f : ℂ → ℂ) (z : ℂ) : ℂ := f z - z * f z

private theorem mulOneSub_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (mulOneSub f) 0 :=
  hf.fun_sub (analyticAt_id.fun_mul hf)

private theorem mulOneSub_succ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    iteratedDeriv (k+1) (mulOneSub f) 0 =
      iteratedDeriv (k+1) f 0 - ((k : ℂ)+1) * iteratedDeriv k f 0 := by
  unfold mulOneSub
  rw [iteratedDeriv_fun_sub (g := fun z => z * f z) hf.contDiffAt (analyticAt_id.fun_mul hf).contDiffAt,
    iteratedDeriv_fun_mul (f := fun x => x) analyticAt_id.contDiffAt hf.contDiffAt,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

private theorem summand_ode (n : ℕ) :
    mulOneSub (mulOneSub (deriv (summand n))) =ᶠ[𝓝 0]
      fun z => -(3 * (Real.log n : ℂ)) * summand n z := by
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hd := denom_ne (mem_ball_zero_iff.mp hz)
  have hs : HasDerivAt shift (3 / (1-z)^2) z := by
    convert ((hasDerivAt_id' z).const_add (2 : ℂ)).fun_div
      ((hasDerivAt_id' z).const_sub 1) hd using 1
    · rfl
    · ring
  let u := fun k : ℕ => (μ k : ℂ)
  have he : LSeries.term (LSeries.logMul u) (shift z) n =
      (Real.log n : ℂ) * summand n z := by
    by_cases hn : n = 0
    · simp [hn, summand]
    simp [LSeries.term_of_ne_zero hn, summand, u, LSeries.logMul, mul_div_assoc]
  have hf : deriv (summand n) z = -LSeries.term (LSeries.logMul u) (shift z) n *
      (3 / (1-z)^2) := ((LSeries.hasDerivAt_term u n (shift z)).comp z hs).deriv
  simp only [mulOneSub, hf, he]
  field_simp
  ring

private theorem mulOneSub_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    iteratedDeriv k (mulOneSub (deriv f)) 0 =
      iteratedDeriv (k+1) f 0 - (k : ℂ) * iteratedDeriv k f 0 := by
  cases k with
  | zero => simp [mulOneSub]
  | succ k =>
    rw [mulOneSub_succ hf.deriv k, iteratedDeriv_succ' (n := k+1),
      iteratedDeriv_succ' (n := k) (f := f), Nat.cast_succ]

theorem row_eq (n m : ℕ) : iteratedDeriv m (summand n) 0 = (row n m : ℂ) := by
  have ha := summand_analytic n (by simp : ‖(0 : ℂ)‖ < 1)
  have he : summand n 0 = (row n 0 : ℂ) := by
    by_cases hn : n = 0
    · simp [hn, row, summand]
    simp [summand, LSeries.term_of_ne_zero hn, shift, Complex.cpow_ofNat, row]
  induction m using Nat.twoStepInduction with
  | zero => exact he
  | one =>
    have h := (summand_ode n).eq_of_nhds
    simp only [mulOneSub, zero_mul, sub_zero] at h
    rw [iteratedDeriv_one, h, row]
    rw [he]
    push_cast
    rfl
  | more k ih0 ih1 =>
    have h := (summand_ode n).iteratedDeriv_eq (k+1)
    rw [mulOneSub_succ (mulOneSub_analytic ha.deriv), mulOneSub_deriv ha,
      mulOneSub_deriv ha, iteratedDeriv_const_mul_field, ih0, ih1, Nat.cast_succ] at h
    rw [row]
    push_cast
    rw [Complex.natCast_log] at h
    linear_combination h

theorem finiteCoeff_eq (m : ℕ) : finiteCoeff m = (arithmetic m : ℂ) := by
  unfold finiteCoeff coeff truncation arithmetic
  rw [iteratedDeriv_fun_sum (f := summand) (fun n _ =>
      (summand_analytic n (by simp : ‖(0 : ℂ)‖ < 1)).contDiffAt),
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [row_eq]

theorem arithmetic_rate {q : ℝ} :
    RateAtMost finiteCoeff q ↔ ∀ r : ℝ, q < r →
      ∀ᶠ m : ℕ in atTop, |arithmetic m| ≤ r^m := by
  simp only [RateAtMost, finiteCoeff_eq, norm_real, Real.norm_eq_abs]

theorem arithmetic_explicit : ∀ r : ℝ, Real.sqrt (107/100) < r →
    ∀ᶠ m : ℕ in atTop, |arithmetic m| ≤ r^m :=
  arithmetic_rate.mp finite_rate_explicit

/-- The arithmetic side of this equivalence uses only finite real sums. -/
theorem rh_iff_arithmetic :
    RiemannHypothesis ↔ ∀ r : ℝ, 1 < r →
      ∀ᶠ m : ℕ in atTop, |arithmetic m| ≤ r^m :=
  rh_iff_finite_rate.trans arithmetic_rate

theorem arithmetic_rate_iff_window {q : ℝ} (hq : 1 ≤ q) {N : ℕ}
    (hN : 3 ≤ (q^2 - 1) * (1 + (N : ℝ)^2)) :
    (∀ r : ℝ, q < r → ∀ᶠ m : ℕ in atTop, |arithmetic m| ≤ r^m) ↔
      ∀ p ∈ Geometry.heightWindow N, ‖p.val+1‖ ≤ q * ‖p.val-2‖ :=
  arithmetic_rate.symm.trans ((finite_rate_iff hq).trans (germ_rate_iff_window hq hN))

theorem arithmetic_roots :
    (fun m : ℕ => |arithmetic m| ^ (m : ℝ)⁻¹) = roots finiteCoeff := by
  funext m
  rw [roots, finiteCoeff_eq, norm_real, Real.norm_eq_abs]

theorem arithmetic_limsup_bound :
    limsup (fun m : ℕ => |arithmetic m| ^ (m : ℝ)⁻¹) atTop ≤ Real.sqrt (107/100) := by
  rw [arithmetic_roots]
  exact finite_limsup_bound

theorem rh_iff_arithmetic_limsup :
    RiemannHypothesis ↔ limsup (fun m : ℕ => |arithmetic m| ^ (m : ℝ)⁻¹) atTop ≤ 1 := by
  rw [arithmetic_roots, rh_iff_finite_limsup]

/-- An arithmetic growth estimate gives a bound at every return of a
fixed height window. The prefactor is exactly its total multiplicity. -/
theorem window_bound_of_arithmetic {q : ℝ} (hq : 1 ≤ q)
    (h : ∀ r : ℝ, q < r → ∀ᶠ k : ℕ in atTop, |arithmetic k| ≤ r^k) (N m : ℕ) :
    ‖Geometry.windowTrace N m‖ ≤
      (∑ p ∈ Geometry.heightWindow N, (Geometry.depth p.val : ℝ)) *
        Real.exp ((q^2-1) * ((N : ℝ)^2 + 9/4) / 6) ^ m := by
  have hd := (germ_rate_iff_distances hq).mp
    ((finite_rate_iff hq).mp (arithmetic_rate.mpr h))
  rw [Geometry.window_expansion, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hp
  have him : |p.val.im| ≤ (N : ℝ) := by
    rw [← he]
    exact ZeroTail.mem_below.mp hz
  have hq' : 0 ≤ q^2-1 := by nlinarith
  have hu := ((Geometry.point_iff _).mp p.property).2.2
  have hb : p.val.re - 1/2 ≤ (q^2-1) * ((N : ℝ)^2 + 9/4) / 6 := by
    by_cases hr : p.val.re ≤ 1/2
    · exact (sub_nonpos.mpr hr).trans (by positivity)
    have hs := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at hs
    have hn : ‖p.val-2‖^2 ≤ (N : ℝ)^2 + 9/4 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofNat, im_ofNat]
      nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hd p) 2
    rw [mul_pow] at hsq
    linarith [distance_gap p.val, mul_le_mul_of_nonneg_left hn hq']
  rw [norm_mul, Complex.norm_natCast, norm_pow, Geometry.stepBase, norm_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  simpa using Real.exp_le_exp.mpr hb

/-- One zero violating the disk inequality forces infinitely many
violations of the exponential bound, even with a fixed prefactor. -/
theorem arithmetic_spikes (p : Geometry.Point) {q : ℝ} (hq : 1 ≤ q)
    (h : q * ‖p.val-2‖ < ‖p.val+1‖) (C : ℝ) :
    ∃ᶠ m : ℕ in atTop, C * q^m < |arithmetic m| := by
  by_contra! he
  have hq0 := zero_lt_one.trans_le hq
  have hr : RateAtMost finiteCoeff q := by
    apply rate_of_bound (C := C) hq0
    simpa only [finiteCoeff_eq, norm_real, Real.norm_eq_abs] using he
  exact h.not_ge ((germ_rate_iff_distances hq).mp ((finite_rate_iff hq).mp hr) p)

end
end Curvy.MoebiusDisk
