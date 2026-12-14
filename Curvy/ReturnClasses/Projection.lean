module

public import Curvy.ReturnClasses.Pairing

/-! # Observables on the additive quotient

The product TTᵀ is the orthogonal projection onto functions lifted from
the first cohomology group. Its image carries the original coarser return.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open Geometry
noncomputable section

variable (p d : ℕ) [NeZero p]

abbrev lift := inflate p d (Nat.le_succ d)

def average := (p : ℝ)⁻¹ • (lift p d).transpose

def gram := transfer p (d+1) * (transfer p (d+1)).transpose

theorem fiber_size (i : Cell p d) :
    (Finset.univ.filter (fun t : Raw p d => residue p d t = i)).card = p := by
  have onto' : Function.Surjective (residue p d) := ZMod.castHom_surjective _
  have eq (x : Cell p d) :
      (Finset.univ.filter (fun t : Raw p d => residue p d t = x)).card =
      (Finset.univ.filter (fun t : Raw p d => residue p d t = i)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (residue p d).toAddMonoidHom (onto' x) (onto' i)
  have hs := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Raw p d))) (t := (Finset.univ : Finset (Cell p d)))
    (f := residue p d) (by simp)
  simp_rw [eq] at hs
  simp only [Finset.sum_const,Finset.card_univ,Raw,Cell,ZMod.card,nsmul_eq_mul,pow_succ] at hs
  exact Nat.mul_left_cancel (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) d) hs.symm

omit [NeZero p] in
theorem lift_entry (i : Raw p d) (j : Cell p d) :
    lift p d i j = if residue p d i = j then 1 else 0 := rfl

theorem average_lift : average p d * lift p d = 1 := by
  ext i j
  rw [average,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.one_apply]
  simp only [Matrix.transpose_apply,lift_entry]
  by_cases h : i = j
  · subst j
    simp only [ite_true,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    simp [Finset.filter_filter,fiber_size,NeZero.ne p]
  · rw [ite_eq_right h,Finset.sum_eq_zero,mul_zero]
    intro k _
    by_cases hk : residue p d k = i
    · rw [hk,ite_eq_right h,mul_zero]
    · rw [ite_eq_right hk,zero_mul]

theorem gram_factor : gram p d = lift p d * average p d := by
  ext i j
  rw [gram,gram_entry,average,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,lift_entry,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  by_cases h : residue p d i = residue p d j
  · simp [h]
  · simp [h,Ne.symm h]

theorem projection :
    (gram p d).transpose = gram p d ∧ gram p d * gram p d = gram p d := by
  constructor
  · simp only [gram,Matrix.transpose_mul,Matrix.transpose_transpose]
  · rw [gram_factor,Matrix.mul_assoc,← Matrix.mul_assoc (average p d),
      average_lift,Matrix.one_mul]

def observe (f : H p d → ℝ) : Raw p d → ℝ :=
  (lift p d).mulVec (f ∘ (coord p d).symm)

theorem fixed_iff (g : Raw p d → ℝ) :
    (gram p d).mulVec g = g ↔ ∃ f : H p d → ℝ, observe p d f = g := by
  rw [gram_factor,← Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine ⟨(average p d).mulVec g ∘ coord p d,?_⟩
    simpa [observe,Function.comp_def] using h
  · rintro ⟨f,rfl⟩
    rw [observe,Matrix.mulVec_mulVec _ (average p d),average_lift,Matrix.one_mulVec]

/-- This is the same forward square used by the local determinant pencils. -/
theorem intertwine (f : H p d → ℝ) :
    (transfer p (d+1)).mulVec (observe p d f) =
      observe p d (((transfer p d).mulVec (f ∘ (coord p d).symm)) ∘ coord p d) := by
  rw [observe,Matrix.mulVec_mulVec,lift,forward_square,← Matrix.mulVec_mulVec]
  simp [observe,lift,Function.comp_def]

/-- All output functions of T are constant along the fibers. -/
theorem gram_transfer :
    gram p d * transfer p (d+1) = transfer p (d+1) := by
  ext i j
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [Matrix.mul_apply]
  have row (k : Raw p d) : gram p d i k * transfer p (d+1) k j =
      if residue p d k = residue p d i then (p : ℝ)⁻¹ * transfer p (d+1) i j else 0 := by
    rw [gram,gram_entry]
    by_cases h : residue p d k = residue p d i
    · rw [ite_eq_left h.symm,ite_eq_left h]
      simp only [transfer,Matrix.smul_apply,pull,Matrix.of_apply,(same_image p d k i).mpr h]
    · rw [ite_eq_right (Ne.symm h),ite_eq_right h,zero_mul]
  simp only [row,← Finset.sum_filter,Finset.sum_const,fiber_size,nsmul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hp,one_mul]

/-- The projected subspace is forward invariant, but the projection
itself does not commute with forward return, even at the first depth. -/
theorem noncommuting (hp : 1 < p) :
    gram p d * transfer p (d+1) ≠ transfer p (d+1) * gram p d := by
  rw [gram_transfer]
  intro h
  have h00 := congrArg (fun A : Matrix (Raw p d) (Raw p d) ℝ => A 0 0) h
  change transfer p (d+1) 0 0 = (transfer p (d+1) * gram p d) 0 0 at h00
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem _ (Finset.mem_univ 0)] at h00
  · have ht : transfer p (d+1) 0 0 ≠ 0 := by
      simp only [transfer,Matrix.smul_apply,smul_eq_mul,pull,Matrix.of_apply,mul_zero,ite_true,
        mul_one,Cell,ZMod.card]
      positivity
    rw [gram,gram_entry,ite_eq_left rfl] at h00
    have he := mul_left_cancel₀ ht ((mul_one _).trans h00)
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp
    exact (inv_lt_one_of_one_lt₀ h1).ne he.symm
  · intro k _ hk
    simp [transfer,pull,Ne.symm hk]

end
end Curvy.ReturnClasses
