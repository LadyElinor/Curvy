module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! # Finite averages of complex radical values

These are normalized sums of the values on a chosen finite cyclic orbit.
Whether the orbit comes from an arithmetic action is separate input.
-/

@[expose] public section

namespace Curvy.RadicalAverage

/-- Uniform average of a complex value and its successive root-of-unity twists. -/
noncomputable def cyclicAverage (d : ℕ) (z ξ : ℂ) : ℂ :=
  (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, z * ξ ^ j

/-- Only the trivial character survives a full orbit average. -/
theorem cyclicAverage_eq {d : ℕ} (hd : 0 < d) (z ξ : ℂ) (hξ : ξ ^ d = 1) :
    cyclicAverage d z ξ = if ξ = 1 then z else 0 := by
  by_cases h : ξ = 1
  · subst ξ
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp [cyclicAverage, nsmul_eq_mul, hd']
  · have hsum : (∑ j ∈ Finset.range d, ξ ^ j) = 0 := by
      have hprod := geom_sum_mul ξ d
      rw [hξ, sub_self] at hprod
      exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h)
    simp [cyclicAverage, ← Finset.mul_sum, hsum, h]

/-- Choosing another representative in the same orbit leaves the average unchanged. -/
theorem cyclicAverage_shift {d : ℕ} (hd : 0 < d) (z ξ : ℂ) (hξ : ξ ^ d = 1) (k : ℕ) :
    cyclicAverage d (z * ξ ^ k) ξ = cyclicAverage d z ξ := by
  rw [cyclicAverage_eq hd _ _ hξ, cyclicAverage_eq hd _ _ hξ]
  split_ifs with h
  · simp [h]
  · rfl

/-- Repeating every term of the orbit equally often preserves its average. -/
theorem cyclicAverage_repeat {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (z ξ : ℂ) (hξ : ξ ^ d = 1) :
    cyclicAverage (d * r) z ξ = cyclicAverage d z ξ := by
  have hperiod : ξ ^ (d * r) = 1 := by rw [pow_mul, hξ, one_pow]
  rw [cyclicAverage_eq (Nat.mul_pos hd hr) _ _ hperiod, cyclicAverage_eq hd _ _ hξ]

/-- On the k-th powers, exactly the twists annihilated by the k-th power survive. -/
theorem cyclic_moment {d : ℕ} (hd : 0 < d) (z ξ : ℂ) (hξ : ξ ^ d = 1) (k : ℕ) :
    (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, (z * ξ ^ j) ^ k =
      if ξ ^ k = 1 then z ^ k else 0 := by
  have hp : (ξ ^ k) ^ d = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hξ, one_pow]
  rw [← cyclicAverage_eq hd (z ^ k) (ξ ^ k) hp]
  simp only [cyclicAverage, mul_pow, ← pow_mul, Nat.mul_comm k]

end Curvy.RadicalAverage
