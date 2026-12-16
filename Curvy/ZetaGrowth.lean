module

public import Curvy.SpectralTransform

/-! # Growth of the entire regularized completion via its theta integral -/

@[expose] public section
namespace Curvy.ZetaGrowth

open Complex HurwitzZeta MeasureTheory Set SpectralTransform
open scoped Real
noncomputable section

private abbrev P := hurwitzEvenFEPair 0

private theorem kernel_pos {x : ℝ} (hx : 0 < x) :
    ∃ a : ℝ, 0 ≤ a ∧ P.f_modif x = (a : ℂ) := by
  have h : ∀ y : ℝ, 1 < y → 0 ≤ cosKernel 0 y - 1 := by
    intro y hy
    have h := hasSum_nat_cosKernel₀ 0 (show 0 < y by linarith)
    simp only [mul_zero, zero_mul, Real.cos_zero, QuotientAddGroup.mk_zero] at h
    exact h.nonneg fun _ => by positivity
  rcases lt_trichotomy 1 x with ht | ht | ht
  · refine ⟨_, h x ht, ?_⟩
    simp [P, WeakFEPair.f_modif, hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero,
      ht, ht.not_gt]
  · subst x
    exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · have hi : 1 < 1 / x := (one_lt_div hx).mpr ht
    have hm : P.g_modif (1 / x) = ((cosKernel 0 (1/x) - 1 : ℝ) : ℂ) := by
      rw [one_div] at hi
      simp [P, WeakFEPair.g_modif, hurwitzEvenFEPair, hi, hi.not_gt]
    have he := P.hf_modif_FE (1 / x) (by positivity)
    rw [one_div_one_div, hm, smul_eq_mul, show P.ε = 1 from rfl, one_mul,
      ← ofReal_mul] at he
    exact ⟨_, mul_nonneg (by positivity) (h _ hi), he⟩

private def weight (s : ℂ) (x : ℝ) := (x : ℂ) ^ (s - 1) • P.f_modif x

private theorem weight_int (s : ℂ) :
    Integrable (weight s) (volume.restrict (Ioi 0)) :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin s).1

private theorem weight_re (r : ℝ) {x : ℝ} (hx : 0 < x) :
    (weight r x).re = ‖weight r x‖ := by
  obtain ⟨a, ha, he⟩ := kernel_pos hx
  rw [weight, he, smul_eq_mul, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hx.le,
    ← ofReal_mul, ofReal_re, norm_real, Real.norm_of_nonneg (by positivity)]

private theorem paired_powers {x a b u v : ℝ} (hx : 0 < x)
    (hu : u ≤ b) (hv : v ≤ b) (he : u + v = a + b) :
    x^u + x^v ≤ x^a + x^b := by
  have h : 0 ≤ (x^b - x^u) * (x^b - x^v) := by
    rcases le_total x 1 with hx' | hx'
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge hx hx' hu))
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge hx hx' hv))
    exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx' hu))
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx' hv))
  have hp : x^u * x^v = x^a * x^b := by rw [← Real.rpow_add hx, he, Real.rpow_add hx]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx b)
  linarith

/-- Pair the Mellin integrands for s and 1-s before taking the norm.
Their combined mass is bounded by the two real endpoints, which have
equal integrals by reflection. -/
theorem strip_sharp {s : ℂ} {R : ℝ} (hl : 1 - R ≤ s.re) (hu : s.re ≤ R) :
    ‖completedRiemannZeta₀ s‖ ≤ ‖completedRiemannZeta₀ R‖ := by
  let a := (1 - R) / 2
  let b := R / 2
  have h : ‖P.Λ₀ (s/2) + P.Λ₀ ((1-s)/2)‖ ≤ (P.Λ₀ a).re + (P.Λ₀ b).re := by
    have he (r : ℝ) : (P.Λ₀ r).re = ∫ x in Ioi (0 : ℝ), RCLike.re (weight r x) :=
      (integral_re (weight_int r)).symm
    have hi (z : ℂ) : P.Λ₀ z = ∫ x in Ioi (0 : ℝ), weight z x := rfl
    rw [he, he, ← integral_add (weight_int a).re (weight_int b).re,
      hi, hi, ← integral_add (weight_int _) (weight_int _)]
    apply norm_integral_le_of_norm_le ((weight_int a).re.add (weight_int b).re)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    change ‖weight (s / 2) x + weight ((1-s)/2) x‖ ≤ (weight a x).re + (weight b x).re
    apply (norm_add_le _ _).trans
    rw [weight_re a hx, weight_re b hx]
    simp only [weight, norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re]
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply paired_powers hx <;> simp [a, b] <;> linarith
  have he (z : ℂ) : P.Λ₀ (z / 2) = completedRiemannZeta₀ z * 2 :=
    (div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)).symm
  unfold a b at h
  rw [ofReal_div, ofReal_sub, ofReal_one, ofReal_ofNat, ofReal_div, ofReal_ofNat,
    he, he, he, he, completedRiemannZeta₀_one_sub, completedRiemannZeta₀_one_sub,
    ← two_mul, norm_mul, norm_mul] at h
  simp at h
  linarith [re_le_norm (completedRiemannZeta₀ R)]

theorem strip {s : ℂ} {R : ℝ} (hl : 1 - R ≤ s.re) (hu : s.re ≤ R) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ R‖ :=
  (strip_sharp hl hu).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

def seriesBound := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

theorem seriesBound_nonneg : 0 ≤ seriesBound :=
  tsum_nonneg fun _ => by positivity

theorem zeta_nat_bound {k : ℕ} (hk : 1 < k) : ‖riemannZeta k‖ ≤ seriesBound := by
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have he : ∀ n : ℕ, ‖1 / (n : ℂ) ^ k‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    by_cases hn : n = 0
    · simp [hn, show k ≠ 0 by omega]
    have hp : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp hk)
  exact (norm_tsum_le_tsum_norm (h.of_norm_bounded he |>.norm)).trans
    ((h.of_norm_bounded he).norm.tsum_le_tsum he h)

theorem factorial_bound (n : ℕ) : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
  calc
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ = _ := by
      by_cases h : n = 0
      · simp [h]
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem endpoint (n : ℕ) :
    ‖completedRiemannZeta₀ (2 * ((n : ℂ) + 1))‖ ≤
      (seriesBound + 2) * Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
  let s : ℂ := 2 * ((n : ℂ) + 1)
  have hs : 2 ≤ s.re := by simp [s]
  have hn : s ≠ 0 := by intro e; norm_num [e] at hs
  have hz : ‖riemannZeta s‖ ≤ seriesBound := by
    simpa [s] using zeta_nat_bound (k := 2 * (n+1)) (by omega)
  have hπ : ‖(π : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (by simp; linarith)
  have hg : ‖Gammaℝ s‖ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Gammaℝ_def, norm_mul, show s / 2 = n + 1 by unfold s; ring,
      Gamma_nat_eq_factorial, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (by positivity) hπ).trans (factorial_bound n)
  have he : completedRiemannZeta₀ s = riemannZeta s * Gammaℝ s + 1/s + 1/(1-s) := by
    rw [riemannZeta_def_of_ne_zero hn, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith)),
      completedRiemannZeta_eq]
    ring
  change ‖completedRiemannZeta₀ s‖ ≤ _
  rw [he]
  have h₁ : ‖1/s‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith [re_le_norm s]) |>.trans (by norm_num)
  have h₂ : ‖1/(1-s)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_sub_rev]
    apply div_le_self (by norm_num)
    exact le_trans (by simp; linarith) (re_le_norm (s-1))
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h₂).trans ?_)
  rw [norm_mul]
  have h := mul_le_mul hz hg (norm_nonneg _) seriesBound_nonneg
  have he₁ : 1 ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    by_cases h : n = 0
    · simp [h]
    exact Real.one_le_exp (mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))
  linarith

def growthRate := 40 * (seriesBound + 2) + 2

theorem growthRate_pos : 0 < growthRate := by
  unfold growthRate
  linarith [seriesBound_nonneg]

/-- Bound on the outer circle used for Jensen's inequality. -/
theorem outer_bound {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hs : ‖s‖ ≤ 4 * T) :
    ‖regular s‖ ≤ Real.exp ((growthRate + 3 * Real.log (3*T)) * T) := by
  let n := ⌈2 * T⌉₊
  have hp : 0 < T := by linarith
  have hn : 2 * T ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) ≤ 3 * T := by
    have h : (n : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hc : ‖completedRiemannZeta₀ s‖ ≤
      2 * ((seriesBound + 2) * Real.exp (3 * T * Real.log (3*T))) := by
    have h := abs_le.mp ((abs_re_le_norm s).trans hs)
    apply (strip (R := 2 * ((n : ℝ) + 1)) (by linarith) (by linarith)).trans
    push_cast
    refine mul_le_mul_of_nonneg_left ((endpoint n).trans ?_) (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by linarith [seriesBound_nonneg])
    apply Real.exp_le_exp.mpr
    exact mul_le_mul hn' (Real.log_le_log (by linarith) hn')
      (Real.log_nonneg (by linarith)) (by positivity)
  have hb : ‖s * (s - 1)‖ ≤ 20 * T ^ 2 := by
    rw [norm_mul]
    have h : ‖s - 1‖ ≤ 5 * T := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    exact (mul_le_mul hs h (norm_nonneg _) (by positivity)).trans_eq (by ring)
  unfold regular
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have he := Real.one_le_exp (show 0 ≤ 3 * T * Real.log (3*T) from
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have hh : 40 * (seriesBound + 2) * T ^ 2 + 1 ≤ Real.exp (growthRate * T) := by
    have hb : 0 ≤ 40 * (seriesBound + 2) := by linarith [seriesBound_nonneg]
    calc
      _ ≤ (40 * (seriesBound + 2) + 1) * T ^ 2 := by nlinarith
      _ ≤ Real.exp (40 * (seriesBound + 2) * T) * (Real.exp T) ^ 2 := by
        apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
        · exact (add_le_add_left (le_mul_of_one_le_right hb ht) _).trans (Real.add_one_le_exp _)
        · exact pow_le_pow_left₀ hp.le (by linarith [Real.add_one_le_exp T]) _
      _ = _ := by rw [sq, ← Real.exp_add, ← Real.exp_add, growthRate]; congr 1; ring
  calc
    _ ≤ 20 * T ^ 2 * (2 * ((seriesBound + 2) * Real.exp (3 * T * Real.log (3*T)))) +
        Real.exp (3 * T * Real.log (3*T)) := add_le_add (mul_le_mul hb hc (norm_nonneg _) (by positivity)) he
    _ = (40 * (seriesBound + 2) * T ^ 2 + 1) * Real.exp (3 * T * Real.log (3*T)) := by ring
    _ ≤ Real.exp (growthRate * T) * Real.exp (3 * T * Real.log (3*T)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end Curvy.ZetaGrowth
