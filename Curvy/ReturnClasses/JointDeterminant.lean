module

public import Curvy.ReturnClasses.MixedCoefficient
public import Curvy.ReturnClasses.Pencils

/-! # One integer determinant for both marked returns

The two axes forget the marks. The mixed coefficient compares them in
a common basis. Extract locally before taking a finite product.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Joint
open Geometry Descent Polynomial
noncomputable section

variable (p d : ℕ) [NeZero p]

def raw (u : ℕ) : Matrix (Raw p d) (Raw p d) ℤ :=
  Matrix.of fun i j => if (p : Raw p d) * (i+u) = j then 1 else 0

def joint (u v : ℕ) : ℤ[X][X] := polynomial (raw p d u) (raw p d v).transpose

theorem normalized (u : ℕ) :
    marked p d u = Real.sqrt ((p : ℝ)⁻¹) • (raw p d u).map (Int.castRingHom ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hr : (Fintype.card (Cell p (d+1)) : ℝ) / Fintype.card (Cell p (d+1+1)) =
      (p : ℝ)⁻¹ := by
    simp only [Cell, ZMod.card, pow_succ, Nat.cast_mul]
    field_simp
  ext i j
  simp only [marked, transfer, hr]
  simp [raw, pull]

private theorem shift_raw (k : ℕ) :
    ∃ e : Equiv.Perm (Raw p d), ∀ u, (raw p d (u+k)).submatrix e e = raw p d u := by
  obtain ⟨c,hc,_⟩ := center p d k
  refine ⟨Equiv.addRight c, fun u => ?_⟩
  ext i j
  have eq : i+c+↑(u+k) = i+(u : Raw p d)+(c+k) := by push_cast; abel
  simp only [Matrix.submatrix_apply, Equiv.coe_addRight, raw, Matrix.of_apply,
    eq, mul_add (p : Raw p d) (i+u), hc, add_right_cancel_iff]

theorem shift (u v k : ℕ) : joint p d (u+k) (v+k) = joint p d u v := by
  obtain ⟨e,he⟩ := shift_raw p d k
  rw [joint, ← relabel _ _ e, he]
  change polynomial _ ((raw p d (v+k)).submatrix e e).transpose = _
  rw [he, joint]

private theorem det_axis (u : ℕ) :
    (1 - (X : ℤ[X]) • (raw p d u).map (C : ℤ →+* ℤ[X])).det = 1 - X := by
  obtain ⟨e,he⟩ := shift_raw p d u
  have h0 := he 0
  rw [zero_add] at h0
  have entry (i j : Raw p d) :
      (1 - (X : ℤ[X]) • (raw p d u).map (C : ℤ →+* ℤ[X])) (e i) (e j) =
        (if i = j then 1 else 0) - (if (p : Raw p d)*i = j then X else 0) := by
    have h : raw p d u (e i) (e j) = raw p d 0 i j := congrFun (congrFun h0 i) j
    simp only [Matrix.sub_apply, Matrix.one_apply, e.injective.eq_iff,
      Matrix.smul_apply, Matrix.map_apply, h, smul_eq_mul]
    simp [raw, apply_ite (C : ℤ →+* ℤ[X]), mul_ite]
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_apply',
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [entry]
    · intro i _ hi
      have hn : (p : Raw p d)*i ≠ i := by simpa using (mt (fixed_cell p (d+1) 0 i).mp hi)
      simp [entry, hn]
  · intro σ _ hn
    have h : ¬∀ i, σ i = i ∨ (p : Raw p d) * σ i = i :=
      fun h => hn (only_diagonal p (d+1) σ h)
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry, hi, hne]), mul_zero]

theorem x_axis (u v : ℕ) : (joint p d u v).eval 0 = 1 - X := by
  change evalRingHom (0 : ℤ[X]) (polynomial _ _) = _
  rw [substitute _ _ _ C (by intro r; simp)]
  simp only [coe_evalRingHom, eval_C, eval_X, zero_smul, sub_zero, det_axis]

theorem y_axis (u v : ℕ) : (joint p d u v).map (evalRingHom 0) = 1 - X := by
  change mapRingHom (evalRingHom (0 : ℤ)) (polynomial _ _) = _
  rw [substitute _ _ _ C (by intro r; simp)]
  simp only [coe_mapRingHom, map_C, coe_evalRingHom, eval_X, map_zero, zero_smul,
    sub_zero, map_X]
  rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul]
  exact det_axis p d v

theorem specialize (u v : ℕ) (s : ℂ) :
    ((joint p d u v).eval 0).eval₂ (Int.castRingHom ℂ) ((p : ℂ)^(-s)) =
      (forward p d u s).det ∧
    ((joint p d u v).map (evalRingHom 0)).eval₂ (Int.castRingHom ℂ) ((p : ℂ)^(s-1)) =
      (reverse p d v s).det := by
  rw [x_axis, y_axis, forward_det, reverse_det, det_pencil, det_dual,
    show -(1-s) = s-1 by ring]
  simp

theorem raw_trace (u : ℕ) : (raw p d u).trace = 1 := by
  obtain ⟨c,hc,hu⟩ := center p d u
  rw [Matrix.trace, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [raw, hc]
  · intro i _ hi
    simp [raw, mt (hu i) hi]

theorem raw_pair (u v : ℕ) :
    (raw p d u * (raw p d v).transpose).trace =
      if u ≡ v [MOD p^d] then (p : ℤ)^(d+1) else 0 := by
  have row (i : Raw p d) : (raw p d u * (raw p d v).transpose) i i =
      if u ≡ v [MOD p^d] then (1 : ℤ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, raw, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, same_image,
      map_add, map_natCast, add_left_cancel_iff, ZMod.natCast_eq_natCast_iff]
    exact if_congr Nat.ModEq.comm rfl rfl
  simp only [Matrix.trace, Matrix.diag_apply, row, Finset.sum_const, Finset.card_univ,
    Raw, Cell, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  split <;> simp

theorem coefficient (u v : ℕ) :
    1 - xy (joint p d u v) = if u ≡ v [MOD p^d] then (p : ℤ)^(d+1) else 0 := by
  rw [joint, xy_polynomial, Matrix.trace_transpose, raw_trace, raw_trace, one_mul,
    sub_sub_cancel, raw_pair]

def extract (P : ℤ[X][X]) : ℝ := ((1 - xy P : ℤ) : ℝ) / p

theorem recover (u v : ℕ) : extract p (joint p d u v) = pairing p d u v := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [extract, coefficient, pairing_eq]
  split
  · push_cast
    rw [pow_succ, mul_div_cancel_right₀ _ hp]
  · simp

theorem mixed_value (u v : ℕ) (s : ℂ) :
    (extract p (joint p d u v) : ℂ) = mixed p d u v s := by
  rw [recover, mixed_eq]

theorem product {I : Type} [Fintype I] [DecidableEq I] (F : Family I) (u v : I → ℕ) :
    (∏ i, extract (F.p i) (joint (F.p i) (F.depth i) (u i) (v i))) = F.readout u v := by
  simp only [recover, Family.factor]

theorem determinant (t : ThreeSites.Triple) {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    (∏ i, extract ((places t).p i)
      (joint ((places t).p i) ((places t).depth i) (t.b*x) (t.a*y))) =
        if t.M ∣ m then (t.M : ℝ) else 0 := by
  rw [product (places t) (fun _ => t.b*x) (fun _ => t.a*y)]
  exact scored_determinant t h

theorem gluing {q : Companions.Chain} {m : Companions.Profile} {x y z : ℕ}
    (h : q.realizes m x y z) :
    (∏ i, extract ((diagram q).p i) (joint ((diagram q).p i) ((diagram q).depth i)
      (incoming q x y i) (outgoing q y z i))) ≠ 0 ↔ q.reuses x y z := by
  rw [product]
  exact joint_iff h

/-- Multiplying the two separate determinants erases the coincidence test. -/
theorem separate_fails (u : ℕ) :
    extract p (C (1-X) * (1-X)) = 0 ∧ extract p (joint p d u u) ≠ 0 := by
  constructor
  · rw [extract, xy, coeff_C_mul, coeff_sub]
    simp [coeff_one]
  · rw [recover, pairing_eq, ite_eq_left (Nat.ModEq.refl _)]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))

end
end Curvy.ReturnClasses.Joint
