module

public import Curvy.PrimeWindow.Tails
public import Curvy.DiskContinuation

/-! # Taylor moments of a one-sided Laplace bound

The real and oscillatory moments use exactly the same nonnegative kernel.
Their sum is bounded above even if the remainder is very negative.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Complex Filter Set MeasureTheory Topology
noncomputable section

/-- Exponential growth is used only off the window and for differentiation. -/
structure Growth (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  bound : ∀ t ≥ 0, |g t| ≤ 6 * Real.exp (3*t)

def laplace (g : ℝ → ℝ) (s : ℂ) :=
  ∫ t in Ioi (0:ℝ), (g t : ℂ) * exp (-(s * t))

def moment (g : ℝ → ℝ) (s : ℂ) (k : ℕ) (z : ℂ) (t : ℝ) :=
  (g t : ℂ) * (t : ℂ)^k * exp ((z-s)*t)

variable {g : ℝ → ℝ} {s z : ℂ} (hg : Growth g)

theorem moment_norm (g : ℝ → ℝ) (s : ℂ) (k : ℕ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖moment g s k z t‖ = |g t| * t^k * Real.exp ((z.re-s.re)*t) := by
  simp [moment, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_exp]

include hg

theorem moment_meas (s : ℂ) (k : ℕ) (z : ℂ) : Measurable (moment g s k z) := by
  have := hg.meas
  unfold moment
  fun_prop

theorem dominates (k : ℕ) (h : z.re < s.re - 5) {t : ℝ} (ht : 0 ≤ t) :
    ‖moment g s k z t‖ ≤ 6 * (k.factorial : ℝ) * Real.exp (-t) := by
  rw [moment_norm g s k z ht]
  have hk := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp t ht k)
  calc
    _ ≤ 6 * Real.exp (3*t) * (Real.exp t * k.factorial) * Real.exp ((z.re-s.re)*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hg.bound t ht) hk (by positivity)
        (by positivity)) (by positivity)
    _ = 6 * (k.factorial : ℝ) * Real.exp (3*t+t+(z.re-s.re)*t) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem moment_int (k : ℕ) (h : z.re < s.re - 5) :
    IntegrableOn (moment g s k z) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (6*(k.factorial : ℝ))).mono'
    (moment_meas hg s k z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact dominates hg k h (le_of_lt ht)

theorem moment_deriv (k : ℕ) (h : z.re < s.re - 5) :
    HasDerivAt (fun w => ∫ t in Ioi (0:ℝ), moment g s k w t)
      (∫ t in Ioi (0:ℝ), moment g s (k+1) z t) z := by
  have hd : {w : ℂ | w.re < s.re - 5} ∈ 𝓝 z :=
    (isOpen_lt continuous_re continuous_const).mem_nhds h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := moment g s k) (F' := moment g s (k+1)) hd
    (.of_forall fun w => (moment_meas hg s k w).aestronglyMeasurable)
    (moment_int hg k h) (moment_meas hg s (k+1) z).aestronglyMeasurable ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul (6*((k+1).factorial : ℝ))) ?_).2
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht w hw
    exact dominates hg _ hw (le_of_lt ht)
  · apply Eventually.of_forall
    intro t w _
    have d := ((((hasDerivAt_id' w).sub_const s).mul_const (t:ℂ)).cexp).const_mul
      ((g t : ℂ) * (t : ℂ)^k)
    convert d using 1 <;> simp only [moment, pow_succ]
    ring

theorem moments (s : ℂ) (k : ℕ) {z : ℂ} (h : z.re < s.re - 5) :
    iteratedDeriv k (fun w => laplace g (s-w)) z =
      ∫ t in Ioi (0:ℝ), moment g s k z t := by
  induction k generalizing z with
  | zero =>
    rw [iteratedDeriv_zero]
    simp [laplace, moment, ← neg_mul, neg_sub]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (fun w => laplace g (s-w)) =ᶠ[𝓝 z]
        fun w => ∫ t in Ioi (0:ℝ), moment g s k w t := by
      filter_upwards [(isOpen_lt continuous_re (continuous_const (y := s.re-5))).mem_nhds h]
        with w hw using ih hw
    rw [he.deriv_eq, (moment_deriv hg k h).deriv]

theorem coeff_eq (hs : 5 < s.re) (k : ℕ) :
    Disk.coeff (fun z => laplace g (s-z)) k =
      ∫ t in Ioi (0:ℝ), moment g s k 0 t / (k.factorial : ℂ) := by
  rw [Disk.coeff, moments hg s k (show (0:ℂ).re < s.re - 5 by simpa using sub_pos.mpr hs),
    integral_div]

variable {θ β U : ℝ}

theorem window_coeff (ha : 1000 ≤ s.re) (hU : 1 ≤ U)
    (hθ : 0 < θ) (hgap : θ < β) (hb : β < 1)
    (hw : ∀ u ∈ Icc U (3*U/2), g u ≤ Real.exp (θ*u)) :
    let k := index s.re U
    ‖Disk.coeff (fun z => laplace g (s-z)) k‖ +
      (Disk.coeff (fun z => laplace g ((s.re:ℂ)-z)) k).re ≤
        (12 * (∫ t in Ioi (0:ℝ), Real.exp (-(β-θ)*t))) * (s.re-β)⁻¹ ^ k := by
  let k := index s.re U
  let f (w : ℂ) (t : ℝ) := moment g w k 0 t / (k.factorial : ℂ)
  have hi (w : ℂ) (h : 5 < w.re) : IntegrableOn (f w) (Ioi 0) :=
    (moment_int hg k (s := w) (z := 0) (by simpa using sub_pos.mpr h)).div_const _
  have hs : 5 < s.re := by linarith
  have hr : 5 < (s.re:ℂ).re := hs
  change ‖Disk.coeff _ k‖ + (Disk.coeff _ k).re ≤ _
  rw [coeff_eq hg hs, coeff_eq hg hr]
  have hr' := hi _ hr
  have hi' := hi _ hs
  have he : (∫ t in Ioi (0:ℝ), f s.re t).re = ∫ t in Ioi (0:ℝ), (f s.re t).re :=
    (integral_re hr').symm
  change ‖∫ t in Ioi (0:ℝ), f s t‖ + (∫ t in Ioi (0:ℝ), f s.re t).re ≤ _
  rw [he]
  refine (add_le_add_left (norm_integral_le_integral_norm _) _).trans ?_
  have hri : IntegrableOn (fun t => (f s.re t).re) (Ioi 0) := hr'.re
  rw [← integral_add hi'.norm hri, mul_right_comm, ← integral_const_mul]
  apply integral_mono_ae (hi'.norm.add hri)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hgap)) 0).const_mul _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have ht0 := le_of_lt (show 0 < t from ht)
  have he₁ : ‖f s t‖ = |g t| * (t^k / k.factorial) * Real.exp (-s.re*t) := by
    unfold f
    rw [norm_div, moment_norm g s k 0 ht0, zero_re, zero_sub, Complex.norm_natCast]
    ring
  have he₂ : (f s.re t).re = g t * (t^k / k.factorial) * Real.exp (-s.re*t) := by
    unfold f
    rw [moment, zero_sub, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_pow,
      ← ofReal_mul, ← ofReal_mul, ← ofReal_natCast, ← ofReal_div, ofReal_re]
    ring
  simp only [Pi.add_apply,he₁,he₂]
  have he₃ := localized (by norm_num : (1:ℝ) ≤ 6) hg.bound ha hU ht0 hθ hgap hb hw
  rcases le_total 0 (g t) with h|h
  · rw [abs_of_nonneg h]
    dsimp [k]
    linarith only [he₃]
  · rw [abs_of_nonpos h,neg_mul,neg_mul,neg_add_cancel]
    have : 0 < s.re-β := by linarith
    positivity

end
end Curvy.PrimeWindow
