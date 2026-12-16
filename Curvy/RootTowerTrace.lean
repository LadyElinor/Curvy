module

public import Curvy.RootTowerCoefficients
public import Curvy.KummerClasses

/-! # Signed compressions on the dyadic root tower

The positive operator pulls functions back along multiplication by 2ᵐ. To
evaluate the inverse germ, extend a coarse cylinder by zero along its image
under multiplication by 2ᵐ at the finer level, then take the uniform average
over the finer digits above each coarse digit. This determines every matrix
entry without specifying a trace value in advance.
-/

@[expose] public section

namespace Curvy.RootTowerTrace

open Matrix

abbrev Digit (n : ℕ) := ZMod (2 ^ n)

/-- Forget the highest m binary digits. -/
def forget (n m : ℕ) : Digit (n + m) →+* Digit n :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n m)) _

/-- Every coarse cylinder is partitioned into 2ᵐ equally sized finer cylinders. -/
theorem fiber_card (n m : ℕ) (i : Digit n) :
    (Finset.univ.filter (fun t : Digit (n+m) => forget n m t = i)).card = 2 ^ m := by
  let f := forget n m
  have hsurj : Function.Surjective f := ZMod.castHom_surjective _
  have heq (x : Digit n) :
      (Finset.univ.filter (fun t : Digit (n+m) => f t = x)).card =
      (Finset.univ.filter (fun t : Digit (n+m) => f t = i)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hsurj x) (hsurj i)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Digit (n+m)))) (t := (Finset.univ : Finset (Digit n)))
    (f := f) (by simp)
  simp only [Finset.card_univ, ZMod.card] at hsum
  simp_rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, pow_add] at hsum
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) n) hsum.symm

/-- Coarse projection of the image of a cylinder under the positive m-th return. -/
theorem forget_returnDigit (n m : ℕ) (j : Digit n) :
    forget n m (KummerClasses.returnDigit 2 n m j) = 2 ^ m * j := by
  unfold KummerClasses.returnDigit
  rw [map_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_val, ZMod.cast_id]

/-- Lift an indicator from its coarse class to its single inverse-image test
at the fine level, extending by zero outside the returning subgroup. -/
def zeroExtension (n m : ℕ) : Matrix (Digit (n+m)) (Digit n) ℝ :=
  fun t j => if t = KummerClasses.returnDigit 2 n m j then 1 else 0

/-- The inverse pullback sends an image cylinder back to its unique predecessor. -/
theorem zeroExtension_on_image (n m : ℕ) (f : Digit n → ℝ) (j : Digit n) :
    (zeroExtension n m).mulVec f (KummerClasses.returnDigit 2 n m j) = f j := by
  simp [zeroExtension, Matrix.mulVec, dotProduct, ite_mul, (KummerClasses.returnDigit_injective (p := 2) n m).eq_iff]

/-- A cylinder function interpreted on ℤ₂ after applying the true inverse on
the image of multiplication by 2ᵐ, with zero extension on the complement. -/
noncomputable def inverseCylinder (n m : ℕ) (f : Digit n → ℝ) (x : ℤ_[2]) : ℝ :=
  (zeroExtension n m).mulVec f (PadicInt.toZModPow (n+m) x)

theorem inverseCylinder_on_image (n m : ℕ) (f : Digit n → ℝ) (x : ℤ_[2]) :
    inverseCylinder n m f (2 ^ m * x) = f (PadicInt.toZModPow n x) := by
  unfold inverseCylinder
  have h := KummerClasses.returnDigit_reduction (p := 2) n m x
  norm_num only [Nat.cast_ofNat] at h
  rw [← h, zeroExtension_on_image]

theorem inverseCylinder_off_image (n m : ℕ) (f : Digit n → ℝ) {x : ℤ_[2]}
    (hx : ¬ (2 : ℤ_[2]) ^ m ∣ x) : inverseCylinder n m f x = 0 := by
  have hdiff (j : Digit n) :
      PadicInt.toZModPow (n+m) x ≠ KummerClasses.returnDigit 2 n m j := by
    intro h
    have hrep : PadicInt.toZModPow n (j.val : ℤ_[2]) = j := by simp
    have hred : PadicInt.toZModPow (n+m) ((2 : ℤ_[2]) ^ m * (j.val : ℤ_[2])) =
        PadicInt.toZModPow (n+m) x := by
      have hmul := KummerClasses.returnDigit_reduction (p := 2) n m (j.val : ℤ_[2])
      norm_num only [Nat.cast_ofNat] at hmul
      rw [← hmul, hrep, h]
    obtain ⟨c, hc⟩ := (KummerClasses.translate_iff_same_residue (p := 2)
      (n+m) 1 _ _).mpr hred
    apply hx
    refine ⟨(j.val : ℤ_[2]) + 2 ^ n * c, ?_⟩
    rw [hc, pow_add]
    simp
    ring
  simp [inverseCylinder, zeroExtension, Matrix.mulVec, dotProduct, hdiff]

/-- Equal cylinder functions at any two depths give the same inverse return on ℤ₂.
This allows the depth-raising maps to act on the union of the cylinder functions. -/
theorem inverseCylinder_congr (n k m : ℕ) (f : Digit n → ℝ) (g : Digit k → ℝ)
    (h : ∀ x : ℤ_[2], f (PadicInt.toZModPow n x) = g (PadicInt.toZModPow k x)) :
    inverseCylinder n m f = inverseCylinder k m g := by
  funext x
  by_cases hx : (2 : ℤ_[2]) ^ m ∣ x
  · obtain ⟨y, rfl⟩ := hx
    simpa only [inverseCylinder_on_image] using h y
  · rw [inverseCylinder_off_image n m f hx, inverseCylinder_off_image k m g hx]

/-- Conditional expectation onto the coarse digits under uniform cylinder mass. -/
noncomputable def conditionalMean (n m : ℕ) : Matrix (Digit n) (Digit (n+m)) ℝ :=
  fun i t => if forget n m t = i then
    ((Finset.univ.filter (fun s : Digit (n+m) => forget n m s = i)).card : ℝ)⁻¹ else 0

/-- The one-step conditional expectation matrix is exactly the
two-child transfer on the coefficient spaces. -/
theorem conditionalMean_one_apply (n : ℕ) (f : Digit (n+1) → ℝ) :
    (conditionalMean n 1).mulVec f = RootTowerCoefficients.average n f := by
  funext i
  have hpair : (Finset.univ.filter (fun t : Digit (n+1) ↦ forget n 1 t = i)) =
      {RootTowerCoefficients.low n i, RootTowerCoefficients.high n i} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hf := RootTowerCoefficients.fiber_pair n t
      change RootTowerCoefficients.reduction n t = i at h
      rwa [h] at hf
    · rintro (rfl | rfl)
      · simp [RootTowerCoefficients.low]
      · rw [RootTowerCoefficients.high, map_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_self, add_zero]
  have hne : RootTowerCoefficients.low n i ∉ ({RootTowerCoefficients.high n i} : Finset _) := by
    simpa only [Finset.mem_singleton] using RootTowerCoefficients.lifts_ne n i
  simp only [conditionalMean, Matrix.mulVec, dotProduct, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [fiber_card, hpair, Finset.sum_insert hne, Finset.sum_singleton]
  change (((2 ^ 1 : ℕ) : ℝ)⁻¹ * f (RootTowerCoefficients.low n i) +
    ((2 ^ 1 : ℕ) : ℝ)⁻¹ * f (RootTowerCoefficients.high n i)) =
    (f (RootTowerCoefficients.low n i) + f (RootTowerCoefficients.high n i)) / 2
  norm_num
  ring

/-- The matrix used in the signed trace acts by the forward coefficient map. -/
theorem forwardMatrix_apply (n m : ℕ) (f : Digit n → ℝ) :
    (DyadicResidues.returnMatrix n m).mulVec f = RootTowerCoefficients.forward n m f := by
  funext i
  exact DyadicResidues.returnMatrix_apply n m f i

/-- The finite compression of the zero-extended inverse pullback. -/
noncomputable def inverseCompression (n m : ℕ) : Matrix (Digit n) (Digit n) ℝ :=
  conditionalMean n m * zeroExtension n m

theorem inverseCompression_eq (n m : ℕ) :
    inverseCompression n m = ((2 : ℝ) ^ m)⁻¹ • (DyadicResidues.returnMatrix n m).transpose := by
  ext i j
  simp [inverseCompression, Matrix.mul_apply, conditionalMean, zeroExtension, fiber_card,
    DyadicResidues.returnMatrix, forget_returnDigit, mul_ite]

/-- Repeating a forward return composes the actual doubling pullback matrices. -/
theorem forward_add (n m k : ℕ) :
    DyadicResidues.returnMatrix n (m+k) =
    DyadicResidues.returnMatrix n m * DyadicResidues.returnMatrix n k := by
  ext i j
  simp only [DyadicResidues.returnMatrix, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  simp [pow_add, mul_assoc, mul_left_comm]

/-- The second reverse compression is the genuine repetition of the first at fixed
depth, and similarly for all iterates. -/
theorem inverse_add (n m k : ℕ) :
    inverseCompression n (m+k) = inverseCompression n k * inverseCompression n m := by
  rw [inverseCompression_eq, inverseCompression_eq, inverseCompression_eq, forward_add,
    Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add, mul_inv, mul_comm]

/-- At every cylinder depth, the forward and inverse finite traces have these
values. The inverse is a compressed partial return, not the inverse matrix. -/
theorem signed_traces (n m : ℕ) (hm : 0 < m) :
    (DyadicResidues.returnMatrix n m).trace = 1 ∧
    (inverseCompression n m).trace = ((2 : ℝ) ^ m)⁻¹ := by
  have h := DyadicResidues.returnMatrix_trace n m hm
  exact ⟨h, by rw [inverseCompression_eq, Matrix.trace_smul, Matrix.trace_transpose, h, smul_eq_mul,
    mul_one]⟩

/-- All four traces are independent of the observation depth, including n=0. -/
theorem first_two_signed (n : ℕ) :
    ((DyadicResidues.returnMatrix n 1).trace, (DyadicResidues.returnMatrix n 2).trace,
      (inverseCompression n 1).trace, (inverseCompression n 2).trace) =
      (1, 1, 1/2, 1/4) := by
  obtain ⟨hf, hi⟩ := signed_traces n 1 (by decide)
  obtain ⟨hf', hi'⟩ := signed_traces n 2 (by decide)
  rw [hf, hf', hi, hi']
  norm_num

/-- One coarse constant suffices to distinguish the true depth-raising return from
its compressions: above the odd class the fine compression disagrees with the
level-zero answer. Thus constancy of the traces does not assert intertwining
of the compressed operators with refinement. -/
theorem compression_changes_under_refinement :
    (inverseCompression 0 1).mulVec (fun _ => 1) 0 = 1/2 ∧
    (inverseCompression 1 1).mulVec (fun _ => 1) 1 = 0 := by
  have hzero : (2 : Digit 0) = 0 := by decide
  have htwo : (2 : Digit 1) = 0 := by decide
  have hne : (0 : Digit 1) ≠ 1 := by decide
  constructor
  · simp [inverseCompression_eq, Matrix.mulVec, dotProduct, DyadicResidues.returnMatrix, hzero, ZMod.card]
  · simp [inverseCompression_eq, Matrix.mulVec, dotProduct, DyadicResidues.returnMatrix, htwo, hne]

/-- Limit of finite-dimensional compressed traces, with both signs and both returns.
This limit is a statement about the traces of the approximants. -/
theorem four_trace_limit :
    Filter.Tendsto (fun n : ℕ =>
      ((DyadicResidues.returnMatrix n 1).trace, (DyadicResidues.returnMatrix n 2).trace,
        (inverseCompression n 1).trace, (inverseCompression n 2).trace))
      Filter.atTop (nhds (1, 1, 1/2, 1/4)) := by
  simp_rw [first_two_signed]
  exact tendsto_const_nhds

end Curvy.RootTowerTrace
