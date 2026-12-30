module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Observed moments of reversible phase transport

The bilateral shift is a permutation of integer sites. Its normalized
geometric state's return coefficient decays although the shift preserves
the squared norm. The observation is not an ordinary trace of the shift.
-/

@[expose] public noncomputable section
namespace Curvy.WaveMoments

def profile (r : ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ i then r ^ i.toNat else 0

def shift (m : ℤ) (f : ℤ → ℝ) (i : ℤ) : ℝ := f (i + m)

theorem shift_inverse (m : ℤ) (f : ℤ → ℝ) :
    shift (-m) (shift m f) = f := by
  funext i
  simp [shift]

theorem shift_squared_norm (m : ℤ) (f : ℤ → ℝ) :
    ∑' i : ℤ, (shift m f i)^2 = ∑' i : ℤ, (f i)^2 := by
  exact (Equiv.addRight m).tsum_eq (fun i => (f i)^2)

def overlap (r : ℝ) (m : ℤ) : ℝ :=
  (1-r^2) * ∑' i : ℤ, profile r i * shift m (profile r) i

/-- The positive overlap is a convergent geometric series on the actual
integer-indexed state, not an assumed damping law. -/
theorem hasSum_overlap (r : ℝ) (hr : 0 < r) (h1 : r < 1) (m : ℕ) :
    HasSum (fun i : ℤ => profile r i * shift (m : ℤ) (profile r) i)
      ((r^m) * (1-r^2)⁻¹) := by
  have h : ‖r^2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have hs := (hasSum_geometric_of_norm_lt_one h).mul_left (r^m)
  suffices hsum : HasSum (fun i : ℤ => profile r i * shift (m : ℤ) (profile r) i)
      (r^m * (1-r^2)⁻¹ + 0) by simpa using hsum
  apply HasSum.of_nat_of_neg_add_one
  · convert hs using 1
    · funext n
      have hn : (0 : ℤ) ≤ (n : ℤ) + (m : ℤ) := by positivity
      simp [profile, shift, hn, Int.toNat_add, pow_add]
      ring
  · have hz : (fun n : ℕ => profile r (-(↑n + 1)) *
        shift (m : ℤ) (profile r) (-(↑n + 1))) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      have hn : ¬ (0 : ℤ) ≤ -(↑n + 1) := by omega
      simp only [profile, ite_eq_right hn, zero_mul]
    rw [hz]
    exact hasSum_zero

theorem overlap_forward (r : ℝ) (hr : 0 < r) (h1 : r < 1) (m : ℕ) :
    overlap r (m : ℤ) = r^m := by
  rw [overlap, (hasSum_overlap r hr h1 m).tsum_eq]
  have h : 1-r^2 ≠ 0 := by nlinarith
  field_simp

theorem overlap_symmetric (r : ℝ) (m : ℤ) : overlap r (-m) = overlap r m := by
  unfold overlap
  congr 1
  have h := (Equiv.addRight m).tsum_eq
    (fun i : ℤ => profile r i * shift (-m) (profile r) i)
  simpa [shift, mul_comm] using h.symm

theorem overlap_reverse (r : ℝ) (hr : 0 < r) (h1 : r < 1) (m : ℕ) :
    overlap r (-(m : ℤ)) = r^m := by
  rw [overlap_symmetric, overlap_forward r hr h1]

theorem normalized_state (r : ℝ) (hr : 0 < r) (h1 : r < 1) :
    HasSum (fun i : ℤ => (Real.sqrt (1-r^2) * profile r i)^2) 1 := by
  have h : 0 ≤ 1-r^2 := by nlinarith
  have hs := (hasSum_overlap r hr h1 0).mul_left (1-r^2)
  convert hs using 1
  · funext i
    rw [mul_pow, Real.sq_sqrt h]
    simp [shift, pow_two]
  · simp only [pow_zero, one_mul]
    exact (mul_inv_cancel₀ (by nlinarith : 1-r^2 ≠ 0)).symm

theorem normalized_overlap (r : ℝ) (hr : 0 < r) (h1 : r < 1) (m : ℤ) :
    (∑' i : ℤ, (Real.sqrt (1-r^2) * profile r i) *
      (shift m (fun j => Real.sqrt (1-r^2) * profile r j) i)) = overlap r m := by
  unfold overlap
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  have h : 0 ≤ 1-r^2 := by nlinarith
  calc
    _ = (Real.sqrt (1-r^2))^2 * (profile r i * profile r (i+m)) := by
      unfold shift
      ring
    _ = _ := by rw [Real.sq_sqrt h]; rfl

/-- A nontrivial observed coefficient need not be a unit-modulus eigenvalue. -/
theorem strict_first_overlap (r : ℝ) (hr : 0 < r) (h1 : r < 1) :
    0 < overlap r 1 ∧ overlap r 1 < 1 := by
  have h := overlap_forward r hr h1 1
  simp only [Nat.cast_one, pow_one] at h
  change 0 < overlap r (1 : ℤ) ∧ overlap r (1 : ℤ) < 1
  rw [h]
  exact ⟨hr, h1⟩

/-- Finite rank-one observation: trace(P A) is a matrix coefficient,
not trace(A). No invariance of P under A is assumed. -/
def observer {I : Type*} (v : I → ℝ) : Matrix I I ℝ :=
  fun i j => v i * v j

theorem trace_observed {I : Type*} [Fintype I] (v : I → ℝ) (A : Matrix I I ℝ) :
    (observer v * A).trace = ∑ i, ∑ j, v i * v j * A j i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, observer]

end Curvy.WaveMoments
