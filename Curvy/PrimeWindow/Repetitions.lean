module

public import Curvy.PrimeWindow.RootWeights
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Repeated prime traversals at the square samples

Removing the radical separately in each LCM layer leaves a total
logarithmic cost asymptotic to 2 n². Prime squares alone supply the
leading constant. The result uses the ordinary prime number theorem.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset Real Filter Topology Chebyshev ThreeSites
noncomputable section

/-- The contribution of distinct primes, once per layer. -/
def primeCube (n : ℕ) := layerSum (fun x => theta x - x) n

def squareRows (n : ℕ) := layerSum (fun x => theta (√x)) n

def radicalLayers (N m : ℕ) := ∏ j ∈ Ioc 0 m, radical (N/j).lcmUpto

def repeatLayers (N m : ℕ) :=
  ∏ j ∈ Ioc 0 m, ((N/j).lcmUpto / radical (N/j).lcmUpto)

theorem radical_lcm (n : ℕ) : radical n.lcmUpto = primorial n := by
  rw [radical,Nat.primeFactors_lcmUpto,Nat.primesLE_eq_filter_range]
  rfl

theorem radical_split (N m : ℕ) :
    radicalLayers N m * repeatLayers N m = layers N m := by
  rw [radicalLayers,repeatLayers,layers,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)

theorem radical_log (n : ℕ) :
    primeCube n = log (radicalLayers (n^3) n) - (n:ℝ)^3 * (harmonic n:ℝ) := by
  unfold primeCube layerSum radicalLayers
  rw [sum_sub_distrib,Nat.cast_prod,log_prod,harmonic_sum,mul_sum]
  · congr 1
    · apply sum_congr rfl
      intro j _
      rw [theta_eq_log_primorial,Nat.floor_div_natCast,
        ← Nat.cast_pow,Nat.floor_natCast,radical_lcm]
  · exact fun j _ => Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos
      (Nat.prod_primeFactors_dvd _) (Nat.lcmUpto_pos _)).ne'

theorem repeat_log (n : ℕ) :
    log (repeatLayers (n^3) n) = cube n - primeCube n := by
  have h := layers_pos (n^3) n
  rw [← radical_split] at h
  have h₁ : 0 < radicalLayers (n^3) n := Nat.pos_of_mul_pos_right h
  have h₂ : 0 < repeatLayers (n^3) n := Nat.pos_of_mul_pos_left h
  rw [cube,layerError,radical_log,← radical_split,Nat.cast_mul,
    log_mul (by positivity) (by positivity),Nat.cast_pow]
  ring

theorem correction_eq (n : ℕ) :
    cube n - primeCube n = layerSum (fun t => psi t - theta t) n := by
  rw [cube_eq,primeCube,layerSum,layerSum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem prime_le_cube (n : ℕ) : primeCube n ≤ cube n := by
  rw [← sub_nonneg,correction_eq]
  exact sum_nonneg fun _ _ => sub_nonneg.mpr (theta_le_psi _)

private theorem small_roots {a : ℝ} (ha : 0 < a) (hu : a < 1/2) :
    Tendsto (fun x : ℝ => psi (x^a) / √x) atTop (𝓝 0) := by
  have h := (tendsto_psi_div_atTop.comp (tendsto_rpow_atTop ha)).mul
    (tendsto_rpow_neg_atTop (sub_pos.mpr hu))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,neg_sub,rpow_sub hx,sqrt_eq_rpow]
  have hp := rpow_pos_of_pos hx a
  field_simp

theorem repetition_root :
    Tendsto (fun x : ℝ => (psi x - theta x) / √x) atTop (𝓝 1) := by
  have h := tendsto_psi_div_atTop.comp tendsto_sqrt_atTop
  have h₃ := small_roots (a := (3:ℝ)⁻¹) (by norm_num) (by norm_num)
  have h₅ := small_roots (a := (5:ℝ)⁻¹) (by norm_num) (by norm_num)
  have h' := (h.add h₃).add h₅
  rw [add_zero,add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have he := psi_sub_theta_ge_psi_add_psi_add_psi hx
    simp only [sqrt_eq_rpow,one_div]
    exact le_trans (le_add_of_nonneg_right (psi_nonneg _))
      ((le_add_of_nonneg_right (psi_nonneg _)).trans he)
  · filter_upwards with x
    simp only [Function.comp_apply,← add_div]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    rw [sqrt_eq_rpow,one_div]
    exact psi_sub_theta_le_psi_add_psi_add_psi x

theorem correction_limit :
    Tendsto (fun n : ℕ => (cube n - primeCube n) / (n:ℝ)^2) atTop (𝓝 2) := by
  simp only [correction_eq]
  exact transfer_root repetition_root

theorem repeat_limit :
    Tendsto (fun n : ℕ => log (repeatLayers (n^3) n) / (n:ℝ)^2) atTop (𝓝 2) := by
  simp only [repeat_log]
  exact correction_limit

theorem squares_limit :
    Tendsto (fun n : ℕ => squareRows n / (n:ℝ)^2) atTop (𝓝 2) :=
  transfer_root (f := fun x => theta (√x)) (tendsto_theta_div_atTop.comp tendsto_sqrt_atTop)

theorem higher_limit :
    Tendsto (fun n : ℕ => (cube n - primeCube n - squareRows n) / (n:ℝ)^2)
      atTop (𝓝 0) := by
  simpa only [sub_self,← sub_div] using correction_limit.sub squares_limit

end
end Curvy.PrimeWindow
