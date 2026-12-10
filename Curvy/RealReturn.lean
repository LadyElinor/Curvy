module

public import Curvy.LocalDilation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # The real log-modulus observable under dyadic returns

When a nonzero complex evaluation is raised to a positive power, its log
modulus is multiplied by that power. We compute displacement-tube masses
for this real observable with Lebesgue measure. The product with the known
dyadic factor tests the scalar product model on the two observed coordinates.
An ambient arithmetic trace would require a choice of coefficients and a
descent theorem.
-/

@[expose] public section

namespace Curvy.RealReturn

open MeasureTheory

/-- Any choice of an n-th root has the same log modulus for n > 0. -/
theorem log_norm_of_pow_eq {w z : ℂ} {n : ℕ} (hn : 0 < n) (h : w ^ n = z) :
    Real.log ‖w‖ = Real.log ‖z‖ / n := by
  rw [← h, norm_pow, Real.log_pow]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).2 (mul_comm _ _)

/-- Normalized scalar fixed-point mass for a real dilation. -/
noncomputable def rawFactor (a : ℝ) : ℝ := |1 - a|⁻¹

/-- The factor for the positive Haar half-density pullback. -/
noncomputable def halfDensityFactor (a : ℝ) : ℝ := Real.sqrt |a| * rawFactor a

/-- The Lebesgue mass of the displacement tube divided by the width of the
test interval, at every positive resolution. -/
theorem displacement_tube_mass {a r : ℝ} (ha : a ≠ 1) (hr : 0 < r) :
    volume.real {x : ℝ | |x - a * x| ≤ r} / (2 * r) = rawFactor a := by
  have hd : 0 < |1 - a| := abs_pos.mpr (sub_ne_zero.mpr ha.symm)
  have hrad : 0 ≤ r / |1 - a| := (div_pos hr hd).le
  have hset : {x : ℝ | |x - a * x| ≤ r} = Set.Icc (-(r / |1-a|)) (r / |1-a|) := by
    ext x
    change |x - a * x| ≤ r ↔ _ ≤ x ∧ x ≤ _
    rw [show x - a * x = x * (1-a) by ring, abs_mul, ← le_div_iff₀ hd, abs_le]
  rw [hset, Real.volume_real_Icc_of_le (neg_le_self hrad)]
  unfold rawFactor
  field_simp
  norm_num

/-- Raw factors at an expanding return and its inverse. -/
theorem raw_pair {a : ℝ} (ha : 1 < a) :
    rawFactor a = 1 / (a - 1) ∧ rawFactor a⁻¹ = a / (a - 1) := by
  have hp : 0 < a := zero_lt_one.trans ha
  have hinv : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hsub : 1 - a⁻¹ = (a - 1) / a := by field_simp
  constructor
  · simp [rawFactor, abs_of_neg (sub_neg.mpr ha), one_div]
  · rw [rawFactor, abs_of_pos (sub_pos.mpr hinv), hsub, inv_div]

/-- Haar half-density factors agree at the two orientations. -/
theorem halfDensity_pair {a : ℝ} (ha : 1 < a) :
    halfDensityFactor a = Real.sqrt a / (a - 1) ∧
    halfDensityFactor a⁻¹ = Real.sqrt a / (a - 1) := by
  have hp : 0 < a := zero_lt_one.trans ha
  have hs := Real.sqrt_pos.mpr hp
  have hraw := raw_pair ha
  constructor
  · rw [halfDensityFactor, abs_of_pos hp, hraw.1, one_div, div_eq_mul_inv]
  · have hmul : (Real.sqrt a)⁻¹ * a = Real.sqrt a := by
      calc
        _ = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by rw [Real.mul_self_sqrt hp.le]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    rw [halfDensityFactor, abs_of_pos (inv_pos.mpr hp), Real.sqrt_inv, hraw.2,
      ← mul_div_assoc, hmul]

/-- Exact forward and backward raw factors for the primitive dyadic return
and its first repetition on this real coordinate. -/
theorem first_two_raw :
    rawFactor 2 = 1 ∧ rawFactor (2 : ℝ)⁻¹ = 2 ∧
    rawFactor 4 = 1/3 ∧ rawFactor (4 : ℝ)⁻¹ = 4/3 := by
  norm_num [rawFactor]

/-- If scalar half-density traces on the dyadic and real coordinates multiply,
the product per unit primitive length is 1/(2ᵐ−1) in either orientation. -/
theorem dyadic_real_product (m : ℕ) (hm : 0 < m) :
    let q := (2 : ℝ) ^ m
    let u := (2 : ℚ_[2]) ^ m
    LocalDilation.centeredFactor u * halfDensityFactor q = 1 / (q - 1) ∧
    LocalDilation.centeredFactor u⁻¹ * halfDensityFactor q⁻¹ = 1 / (q - 1) := by
  dsimp only
  have hq : 1 < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  have hs : Real.sqrt ((2 : ℝ) ^ m) ≠ 0 := (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'
  obtain ⟨df, db⟩ := LocalDilation.prime_power_returns (p := 2) m hm
  norm_num only [Nat.cast_ofNat] at df db
  obtain ⟨rf, rb⟩ := halfDensity_pair hq
  rw [df.2, db.2, rf, rb]
  simp only [and_self]
  rw [← mul_div_assoc, one_div, inv_mul_cancel₀ hs, one_div]

end Curvy.RealReturn
