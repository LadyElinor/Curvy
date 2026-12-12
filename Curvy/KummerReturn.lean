module

public import Curvy.LocalDilation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A triangular return on two dyadic coordinates

On the cyclotomic and radical coordinates a change of lift can act by a
unit and a shear. This calculation concerns the linear return on the
two-dimensional target. It uses the inverse norm of its displacement
determinant as the scalar fixed-point factor.
-/

@[expose] public section

namespace Curvy.KummerReturn

/-- The return on two coordinates, with multiplier a, unit twist e and shear c. -/
noncomputable def returnMatrix (a e c : ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  a • !![e, 0; c, 1]

/-- The displacement determinant is independent of the shear. -/
theorem displacement_det (a e c : ℚ_[2]) :
    (1 - returnMatrix a e c).det = (1 - a * e) * (1 - a) := by
  simp [Matrix.det_fin_two, returnMatrix, Matrix.sub_apply, smul_eq_mul]

/-- Inverse norm of the displacement determinant on the two-dimensional target. -/
noncomputable def rawFactor (a e c : ℚ_[2]) : ℝ := ‖(1 - returnMatrix a e c).det‖⁻¹

/-- The joint factor is the product of the cyclotomic and the extra-coordinate factors. -/
theorem rawFactor_eq_mul (a e c : ℚ_[2]) :
    rawFactor a e c = ‖1 - a * e‖⁻¹ * ‖1 - a‖⁻¹ := by
  rw [rawFactor, displacement_det, norm_mul, mul_inv]

private theorem norm_two_pow (m : ℕ) : ‖(2 : ℚ_[2]) ^ m‖ = ((2 : ℝ) ^ m)⁻¹ := by
  simpa only [norm_pow, inv_pow, Nat.cast_ofNat] using
    congrArg (fun y : ℝ ↦ y ^ m) (Padic.norm_p (p := 2))

private theorem coordinate_factors (m : ℕ) (hm : 0 < m) (e : ℚ_[2]) (he : ‖e‖ = 1) :
    let a := (2 : ℚ_[2]) ^ m
    ‖1 - a * e‖⁻¹ = 1 ∧ ‖1 - a⁻¹ * e‖⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
  have hn := norm_two_pow m
  constructor
  · exact ((LocalDilation.shell_factors (p := 2) m hm _).1
      (by simpa only [norm_mul, he, mul_one, Nat.cast_ofNat] using hn)).1
  · simpa only [Nat.cast_ofNat] using ((LocalDilation.shell_factors (p := 2) m hm _).2
      (by simp only [norm_mul, norm_inv, hn, he, mul_one, inv_inv, Nat.cast_ofNat])).1

/-- For any unit twist and shear, the inverse determinant norm is one on the
forward shell and the square of the one-coordinate factor on the reverse shell. -/
theorem signed_factors (m : ℕ) (hm : 0 < m) (e c : ℚ_[2]) (he : ‖e‖ = 1) :
    let a := (2 : ℚ_[2]) ^ m
    rawFactor a e c = 1 ∧ rawFactor a⁻¹ e c = (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
  obtain ⟨ef, eb⟩ := coordinate_factors m hm e he
  obtain ⟨af, ab⟩ := coordinate_factors m hm 1 norm_one
  simp only [mul_one] at af ab
  dsimp only
  simp only [rawFactor_eq_mul, ef, eb, af, ab, mul_one, sq, and_self]

/-- Dividing by the cyclotomic factor leaves one forward and 2⁻ᵐ backward. -/
theorem relative_factors (m : ℕ) (hm : 0 < m) (e c : ℚ_[2]) (he : ‖e‖ = 1) :
    let a := (2 : ℚ_[2]) ^ m
    rawFactor a e c / ‖1 - a * e‖⁻¹ = 1 ∧
    rawFactor a⁻¹ e c / ‖1 - a⁻¹ * e‖⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
  obtain ⟨ef, eb⟩ := coordinate_factors m hm e he
  obtain ⟨af, ab⟩ := signed_factors m hm e c he
  dsimp only
  rw [ef, eb, af, ab]
  simp [sq]

/-- The same return written on pairs with their sup norm. -/
noncomputable def returnPoint (a e c : ℚ_[2]) (z : ℚ_[2] × ℚ_[2]) : ℚ_[2] × ℚ_[2] :=
  (a * (e * z.1), a * (z.2 + c * z.1))

/-- The matrix and pair descriptions give the same linear return. -/
theorem returnMatrix_apply (a e c x y : ℚ_[2]) :
    (returnMatrix a e c).mulVec ![x, y] =
      ![(returnPoint a e c (x, y)).1, (returnPoint a e c (x, y)).2] := by
  ext i
  fin_cases i <;> simp [returnMatrix, returnPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem triangular_norm {b d s : ℚ_[2]} (hb : 0 < ‖b‖) (hd : ‖d‖ = ‖b‖)
    (hs : ‖s‖ ≤ ‖b‖) (x y : ℚ_[2]) :
    ‖(b * x, d * y + s * x)‖ = ‖b‖ * ‖(x, y)‖ := by
  have hsx : ‖s * x‖ ≤ ‖b‖ * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg x)
  have hdy : ‖d * y‖ = ‖b‖ * ‖y‖ := by rw [norm_mul, hd]
  simp only [Prod.norm_mk, norm_mul b x]
  by_cases hy : ‖y‖ ≤ ‖x‖
  · rw [max_eq_left hy, max_eq_left]
    exact (Padic.nonarchimedean _ _).trans (max_le (hdy.trans_le
      (mul_le_mul_of_nonneg_left hy hb.le)) hsx)
  · have hxy := lt_of_not_ge hy
    have hlt : ‖s * x‖ < ‖d * y‖ := hsx.trans_lt ((mul_lt_mul_of_pos_left hxy hb).trans_eq hdy.symm)
    rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hdy, max_eq_right hxy.le,
      max_eq_right (mul_le_mul_of_nonneg_left hxy.le hb.le)]

/-- On a nonunit shell the sup norm of each displacement has a single
multiplier, independently of the integral shear and the unit twist. -/
theorem displacement_norm {a e c : ℚ_[2]} (ha : ‖a‖ ≠ 1) (he : ‖e‖ = 1) (hc : ‖c‖ ≤ 1)
    (z : ℚ_[2] × ℚ_[2]) : ‖z - returnPoint a e c z‖ = max 1 ‖a‖ * ‖z‖ := by
  have he' : ‖a * e‖ = ‖a‖ := by rw [norm_mul, he, mul_one]
  have hb : ‖1 - a * e‖ = max 1 ‖a‖ := by
    rw [LocalDilation.norm_one_sub (he'.trans_ne ha), he']
  have hd : ‖1 - a‖ = ‖1 - a * e‖ := (LocalDilation.norm_one_sub ha).trans hb.symm
  have hs : ‖-(a * c)‖ ≤ ‖1 - a * e‖ := by
    rw [norm_neg, norm_mul, hb]
    exact (mul_le_of_le_one_right (norm_nonneg a) hc).trans (le_max_right _ _)
  have hv : z - returnPoint a e c z =
      ((1 - a * e) * z.1, (1 - a) * z.2 + -(a * c) * z.1) := by
    ext <;> simp [returnPoint] <;> ring
  rw [hv, triangular_norm (hb ▸ zero_lt_one.trans_le (le_max_left _ _)) hd hs, hb]

/-- Taking the infimum of the target displacement over any nonempty family
of such lifts leaves the same radius. -/
theorem iInf_displacement_norm {ι : Type*} [Nonempty ι] {a : ℚ_[2]} (ha : ‖a‖ ≠ 1)
    (e c : ι → ℚ_[2]) (he : ∀ i, ‖e i‖ = 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (z : ℚ_[2] × ℚ_[2]) :
    (⨅ i, ‖z - returnPoint a (e i) (c i) z‖) = max 1 ‖a‖ * ‖z‖ := by
  simp only [fun i ↦ displacement_norm ha (he i) (hc i) z, ciInf_const]

/-- The forward return preserves the sup radius and the inverse scales it
by 2ᵐ. These pointwise equalities also identify every displacement tube. -/
theorem signed_displacement_norm (m : ℕ) (hm : 0 < m) {e c : ℚ_[2]} (he : ‖e‖ = 1)
    (hc : ‖c‖ ≤ 1) (z : ℚ_[2] × ℚ_[2]) :
    let a := (2 : ℚ_[2]) ^ m
    ‖z - returnPoint a e c z‖ = ‖z‖ ∧
    ‖z - returnPoint a⁻¹ e c z‖ = (2 : ℝ) ^ m * ‖z‖ := by
  have hq : 1 < (2 : ℝ)^m := one_lt_pow₀ (by norm_num) hm.ne'
  have hn := norm_two_pow m
  have hf := hn.trans_lt (inv_lt_one_of_one_lt₀ hq)
  have hb : ‖((2 : ℚ_[2]) ^ m)⁻¹‖ = (2 : ℝ)^m := by rw [norm_inv, hn, inv_inv]
  dsimp only
  rw [displacement_norm hf.ne he hc, max_eq_left hf.le, one_mul,
    displacement_norm (hb.trans_ne hq.ne') he hc, hb, max_eq_right hq.le]
  exact ⟨rfl, rfl⟩

end Curvy.KummerReturn
