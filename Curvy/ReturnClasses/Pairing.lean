module

public import Curvy.ReturnClasses.Complex

/-! # A trace pairing that sees additive classes

Mark a residue return by translating its input. Each individual marked
operator is conjugate to the original one. Comparing two markings in the
same basis, however, detects the difference class.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open Geometry
noncomputable section

variable (p d : ℕ) [NeZero p]

/-- Keep the normalization and the output basis of the original return. -/
def marked (u : ℕ) : Matrix (Raw p d) (Raw p d) ℝ :=
  Matrix.of fun i j => transfer p (d+1) (i+u) j

theorem unmarked : marked p d 0 = transfer p (d+1) := by
  ext i j
  simp [marked]

/-- The affine label map has a unique fixed point. -/
theorem center (u : ℕ) : ∃! c : Raw p d, (p : Raw p d) * (c+u) = c := by
  let f (i : Raw p d) := i - (p : Raw p d) * i
  have hf : Function.Injective f := by
    intro i j h
    change i - (p : Raw p d) * i = j - (p : Raw p d) * j at h
    apply sub_eq_zero.mp
    apply (fixed_cell p (d+1) 0 (i-j)).mp
    rw [pow_one, mul_sub]
    linear_combination -h
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective hf ((p : Raw p d)*u)
  have eq (i : Raw p d) : (p : Raw p d) * (i+u) = i ↔ f i = (p : Raw p d) * u := by
    unfold f
    rw [mul_add, sub_eq_iff_eq_add', eq_comm]
  exact ⟨c,(eq c).mpr hc,fun i hi => hf (((eq i).mp hi).trans hc.symm)⟩

theorem conjugate (u : ℕ) :
    ∃ e : Equiv.Perm (Raw p d), ∀ m : ℕ, ∀ i j,
      (marked p d u ^ m) (e i) (e j) = (transfer p (d+1) ^ m) i j := by
  obtain ⟨c,hc,_⟩ := center p d u
  let e := Equiv.addRight c
  have base (i j : Raw p d) : marked p d u (e i) (e j) = transfer p (d+1) i j := by
    change transfer p (d+1) (i+c+u) (j+c) = _
    simp only [transfer, Matrix.smul_apply, pull, Matrix.of_apply, add_assoc,
      mul_add (p : Raw p d) i, hc, add_right_cancel_iff]
  refine ⟨e,fun m => ?_⟩
  induction m with
  | zero => intros; simp [Matrix.one_apply]
  | succ m ih =>
    intro i j
    rw [pow_succ (marked p d u),pow_succ (transfer p (d+1)),Matrix.mul_apply,Matrix.mul_apply]
    conv_lhs => rw [← Equiv.sum_comp e]
    simp only [ih,base]

/-- The one-direction trace sequence forgets both depth and marking. -/
theorem marked_trace (u m : ℕ) :
    (marked p d u ^ (m+1)).trace = 1 / Real.sqrt ((p : ℝ)^(m+1)) := by
  obtain ⟨e,he⟩ := conjugate p d u
  rw [← transfer_trace p (d+1) m,Matrix.trace,Matrix.trace]
  conv_lhs => rw [← Equiv.sum_comp e]
  simp only [Matrix.diag_apply,he]

/-- This is an extra observable. It is absent from each individual trace. -/
def pairing (u v : ℕ) : ℝ :=
  (marked p d u * (marked p d v).transpose).trace

theorem same_image (i j : Raw p d) :
    (p : Raw p d)*i = (p : Raw p d)*j ↔ residue p d i = residue p d j := by
  rw [← sub_eq_zero,← mul_sub]
  change i-j ∈ Invisible p d ↔ _
  rw [invisible_iff,map_sub,sub_eq_zero]

theorem gram_entry (i j : Raw p d) :
    (transfer p (d+1) * (transfer p (d+1)).transpose) i j =
      if residue p d i = residue p d j then (p : ℝ)⁻¹ else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have norm : (Fintype.card (Cell p (d+1)) : ℝ) / Fintype.card (Cell p (d+1+1)) =
      (p : ℝ)⁻¹ := by
    simp only [Cell,ZMod.card,pow_succ,Nat.cast_mul]
    field_simp
  simp only [Matrix.mul_apply,← same_image]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ ((p : Raw p d)*i))]
  · simp only [Matrix.transpose_apply,transfer,norm,Matrix.smul_apply,smul_eq_mul,pull,
      Matrix.of_apply,ite_true,mul_one]
    by_cases h : (p : Raw p d)*i = (p : Raw p d)*j
    · rw [ite_eq_left h.symm,ite_eq_left h,mul_one,← sq,Real.sq_sqrt (by positivity)]
    · rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,mul_zero]
  · intro k _ hk
    simp [transfer,pull,Ne.symm hk]

/-- Pairing the two directions recognizes exactly the boundaries. -/
theorem pairing_eq (u v : ℕ) :
    pairing p d u v = if u ≡ v [MOD p^d] then (p : ℝ)^d else 0 := by
  have row (i : Raw p d) : (marked p d u * (marked p d v).transpose) i i =
      if u ≡ v [MOD p^d] then (p : ℝ)⁻¹ else 0 := by
    change (transfer p (d+1) * (transfer p (d+1)).transpose) (i+u) (i+v) = _
    simp only [gram_entry,map_add,map_natCast,add_left_cancel_iff,
      ZMod.natCast_eq_natCast_iff]
  simp only [pairing,Matrix.trace,Matrix.diag_apply,row,Finset.sum_const,Finset.card_univ,
    Raw,Cell,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
  split
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [pow_succ,mul_inv_cancel_right₀ hp]
  · rw [mul_zero]

theorem pairing_class (u v : ℕ) :
    pairing p d u v = (Nat.card (H p d) : ℝ) ↔ slot p d u v = 0 := by
  rw [pairing_eq,order,Nat.cast_pow,slot_zero]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  split <;> simp_all [Ne.symm (pow_ne_zero d hp)]

theorem self_pairing :
    (transfer p (d+1) * (transfer p (d+1)).transpose).trace = (Nat.card (H p d) : ℝ) := by
  simpa only [pairing,unmarked] using
    (pairing_class p d 0 0).mpr ((slot_zero p d 0 0).mpr (Nat.ModEq.refl _))

theorem pairing_cancel (x y z : ℕ) :
    pairing p d (x+y) (y+z) = pairing p d x z := by
  rw [pairing_eq,pairing_eq]
  apply if_congr _ rfl rfl
  rw [← slot_zero,← slot_zero,cancel_middle]

end
end Curvy.ReturnClasses
