module

public import Curvy.DigammaAsymptotic
public import Curvy.GammaVertical
public import Curvy.CountingLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The real-place contribution for the unweighted rectangle -/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Contour ArchimedeanFactor
open scoped Real ComplexConjugate
noncomputable section

def arch (T : ℝ) := ∫ t : ℝ in 0..T, density t

theorem gamma_segment (T : ℝ) :
    segment (logDeriv Gammaℝ) (1/2) T = (arch T : ℂ) := by
  let G := fun t => logDeriv Gammaℝ (line (1/2) t)
  have hc : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (gamma_diff (s := line (1/2) t) (by norm_num)).continuousAt.comp
      (show Continuous (line (1/2)) by unfold line; fun_prop).continuousAt
  have he : (∫ t in 0..T, G (-t)) = ∫ t in -T..0, G t := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  change (∫ t in -T..T, G t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) 0)
      (hc.intervalIntegrable 0 T), ← he, add_comm, ← intervalIntegral.integral_add
      (hc.intervalIntegrable ..) ((show Continuous (fun x => G (-x)) from hc.comp continuous_neg).intervalIntegrable ..),
      arch, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _
  have h : line (1/2) (-t) = conj (line (1/2) t) := by simp [line, map_ofNat]
  have e : line (1/2) t = critical t := by simp [line, critical]
  simp only [G, h, gamma_conj, add_conj, e, density_eq]

theorem density_estimate {t : ℝ} (ht : 2 ≤ t) :
    |density t - Real.log (t / (2*π))| ≤ 17 / t := by
  let s : ℂ := 1/4 + (t:ℂ)*I/2
  have hp : 0 < t := by linarith
  have hs : |s.im| = t/2 := by simp [s]; positivity
  have hl : t/2 ≤ ‖s‖ := hs ▸ abs_im_le_norm s
  have hu : ‖s‖ ≤ 1/4 + t/2 := by
    simpa [hs, show s.re = 1/4 by norm_num [s]] using norm_le_abs_re_add_abs_im s
  have hn : 0 < ‖s‖ := by linarith
  have h := DigammaGrowth.log_estimate (s := s) (by norm_num [s]) (by rw [hs]; linarith)
  rw [hs, show 8/(t/2) = 16/t by ring] at h
  have hq := Real.log_le_sub_one_of_pos (show 0 < ‖s‖/(t/2) by positivity)
  rw [Real.log_div hn.ne' (by positivity)] at hq
  have hb : ‖s‖/(t/2)-1 ≤ 1/t := by field_simp; linarith
  have hl' := Real.log_le_log (by positivity) hl
  change |(digamma s).re - Real.log π - _| ≤ _
  rw [← div_div, Real.log_div (by positivity) Real.pi_ne_zero,
    show 17/t = 16/t + 1/t by ring, abs_le]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, one_div_pos.mpr hp]

def main (T : ℝ) := T * (Real.log (T / (2*π)) - 1)

private theorem main_deriv {T : ℝ} (ht : 0 < T) :
    HasDerivAt main (Real.log (T/(2*π))) T := by
  have h := (hasDerivAt_id' T).mul
    ((((hasDerivAt_id' T).div_const (2*π)).log (by positivity)).sub_const 1)
  convert h using 1
  · rfl
  field_simp
  ring

theorem arch_estimate {T : ℝ} (ht : 2 ≤ T) :
    |arch T - main T| ≤ |arch 2 - main 2| + 17 * Real.log T := by
  have hp : 0 < T := by linarith
  have pos (x : ℝ) (hx : x ∈ uIcc 2 T) : 0 < x := by
    rw [uIcc_of_le ht] at hx; linarith [hx.1]
  let L := fun x : ℝ => Real.log (x/(2*π))
  have hi : IntervalIntegrable L volume 2 T := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_id.div_const _).continuousOn.log fun x hx =>
      (div_pos (pos x hx) (by positivity)).ne'
  have he : (∫ t in 2..T, L t) = main T - main 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => main_deriv (pos t h)) hi
  have hk : IntervalIntegrable (fun t : ℝ => 17 * t⁻¹) volume 2 T :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun t h => (pos t h).ne')).intervalIntegrable
  have h : ‖∫ t in 2..T, density t - L t‖ ≤ ∫ t : ℝ in 2..T, 17 * t⁻¹ := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht _ hk
    filter_upwards with t hx
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact density_estimate hx.1.le
  rw [intervalIntegral.integral_sub (continuous_density.intervalIntegrable ..) hi, he,
    intervalIntegral.integral_const_mul, integral_inv (fun h => (pos 0 h).false),
    Real.log_div hp.ne' (by norm_num), Real.norm_eq_abs] at h
  have he' : arch T = arch 2 + ∫ t in 2..T, density t :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_density.intervalIntegrable ..)
      (continuous_density.intervalIntegrable ..)).symm
  rw [he', show arch 2 + (∫ t in 2..T, density t) - main T =
    (arch 2 - main 2) + ((∫ t in 2..T, density t) - (main T - main 2)) by ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

end
end Curvy.Counting
