module

public import Curvy.ReturnClasses.JointDeterminant

/-! # One return per prime, with a product of incidence labels

All coordinates advance at the same time. The two axes each see one
fixed point. The mixed coefficient sees every coordinate and its kernel.
-/

@[expose] public section
namespace Curvy.ReturnClasses.PrimeBlock
open Geometry Descent Polynomial Joint
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [NeZero p] (d : I → ℕ)

abbrev Labels := ∀ i, Raw p (d i)

/-- Pull back along the simultaneous affine map on the product. -/
def block (u : I → ℕ) : Matrix (Labels p d) (Labels p d) ℤ :=
  Matrix.of fun x y => ∏ i, raw p (d i) (u i) (x i) (y i)

def advance (u : I → ℕ) (x : Labels p d) : Labels p d :=
  fun i => p * (x i + u i)

omit [DecidableEq I] [NeZero p] in
theorem entry (u : I → ℕ) (x y : Labels p d) :
    block p d u x y = if advance p d u x = y then 1 else 0 := by
  simp only [block, Matrix.of_apply, raw, Fintype.prod_ite_zero, Finset.prod_const_one]
  exact if_congr funext_iff.symm rfl rfl

theorem block_trace (u : I → ℕ) : (block p d u).trace = 1 := by
  have h := Fintype.prod_sum (fun (i : I) (x : Raw p (d i)) => raw p (d i) (u i) x x)
  change (∏ i, (raw p (d i) (u i)).trace) = (block p d u).trace at h
  rw [← h]
  simp [raw_trace]

theorem block_pair (u v : I → ℕ) :
    (block p d u * (block p d v).transpose).trace =
      ∏ i, (raw p (d i) (u i) * (raw p (d i) (v i)).transpose).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    block, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq I] [Fintype I] in
private theorem fixed (u : I → ℕ) : ∃! x, advance p d u x = x := by
  choose c hc using fun i => (center p (d i) (u i)).exists
  exact ⟨c, funext hc, fun x hx => funext fun i =>
    (center p (d i) (u i)).unique (congrFun hx i) (hc i)⟩

omit [DecidableEq I] [Fintype I] in
/-- A permutation selecting diagonal and return entries can only be
the identity. Iterate in each coordinate to that coordinate's depth. -/
theorem diagonal (u : I → ℕ) (σ : Equiv.Perm (Labels p d))
    (h : ∀ x, σ x = x ∨ advance p d u (σ x) = x) : σ = 1 := by
  obtain ⟨c,hc,_⟩ := fixed p d u
  have step (x : Labels p d) (hx : σ x ≠ x) (i : I) :
      (p : Raw p (d i)) * (σ x i - c i) = x i - c i := by
    have e := congrFun ((h x).resolve_left hx) i
    have f := congrFun hc i
    simp only [advance] at e f
    linear_combination e - f
  have moved (x : Labels p d) (hx : σ x ≠ x) : x = c := by
    funext i
    have back (k : ℕ) (y : Labels p d) (hy : σ y ≠ y) :
        ∃ t : Raw p (d i), (p : Raw p (d i))^k * t = y i - c i := by
      induction k generalizing y with
      | zero => exact ⟨_, by rw [pow_zero, one_mul]⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih (σ y) (fun e => hy (σ.injective e))
        exact ⟨t, by rw [pow_succ' (p : Raw p (d i)) k, mul_assoc, ht, step y hy i]⟩
    obtain ⟨t,ht⟩ := back (d i+1) x hx
    have hz : (p : Raw p (d i))^(d i+1) = 0 := by
      rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    rw [hz,zero_mul] at ht
    exact sub_eq_zero.mp ht.symm
  apply Equiv.ext
  intro x
  change σ x = x
  by_contra hx
  exact hx ((moved (σ x) (fun e => hx (σ.injective e))).trans (moved x hx).symm)

theorem det_axis (u : I → ℕ) :
    (1 - (X : ℤ[X]) • (block p d u).map (C : ℤ →+* ℤ[X])).det = 1-X := by
  obtain ⟨c,hc,hu⟩ := fixed p d u
  have value (x y : Labels p d) :
      (1 - (X : ℤ[X]) • (block p d u).map (C : ℤ →+* ℤ[X])) x y =
      (if x = y then 1 else 0) - (if advance p d u x = y then X else 0) := by
    simp [Matrix.one_apply,entry,apply_ite (C : ℤ →+* ℤ[X]),mul_ite]
  rw [Matrix.det_apply', Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    rw [Finset.prod_eq_single_of_mem c (Finset.mem_univ _)]
    · simp [value, hc]
    · intro x _ hx
      simp [value, mt (hu x) hx]
  · intro σ _ hn
    have h : ¬∀ x, σ x = x ∨ advance p d u (σ x) = x := fun e => hn (diagonal p d u σ e)
    push Not at h
    obtain ⟨x,hx,he⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [value,hx,he]), mul_zero]

def joint (u v : I → ℕ) := polynomial (block p d u) (block p d v).transpose

theorem x_axis (u v : I → ℕ) : (joint p d u v).eval 0 = 1 - X := by
  change evalRingHom (0 : ℤ[X]) (polynomial _ _) = _
  rw [substitute _ _ _ C (by intro r; simp)]
  simp only [coe_evalRingHom, eval_C, eval_X, zero_smul, sub_zero, det_axis]

theorem y_axis (u v : I → ℕ) : (joint p d u v).map (evalRingHom 0) = 1 - X := by
  change mapRingHom (evalRingHom (0 : ℤ)) (polynomial _ _) = _
  rw [substitute _ _ _ C (by intro r; simp)]
  simp only [coe_mapRingHom, map_C, coe_evalRingHom, eval_X, map_zero, zero_smul,
    sub_zero, map_X]
  rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul]
  exact det_axis p d v

theorem mixed (u v : I → ℕ) :
    1 - xy (joint p d u v) =
      ∏ i, (1 - xy (Joint.joint p (d i) (u i) (v i))) := by
  simp only [joint, Joint.joint, xy_polynomial, Matrix.trace_transpose, block_trace,
    raw_trace, one_mul, sub_sub_cancel, block_pair]

theorem invisible_size (e : ℕ) : Nat.card (Invisible p e) = p := by
  have hker : Invisible p e = (residue p e).toAddMonoidHom.ker := by
    ext x
    exact invisible_iff p e x
  have hs : Function.Surjective (residue p e).toAddMonoidHom :=
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ e))
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Invisible p e)
  rw [hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv,
    Nat.card_zmod, Nat.card_zmod] at h
  rw [hker]
  exact Nat.mul_left_cancel (NeZero.pos _) (h.symm.trans (pow_succ p e))

omit [DecidableEq I] in
theorem lost_size : Nat.card (∀ i, Invisible p (d i)) = p ^ Fintype.card I := by
  rw [Nat.card_pi]
  simp only [invisible_size,Finset.prod_const,Finset.card_univ]

/-- Divide by the number of label changes killed by one simultaneous return. -/
def extract (P : ℤ[X][X]) : ℝ :=
  ((1 - xy P : ℤ) : ℝ) / Nat.card (∀ i, Invisible p (d i))

theorem recover (u v : I → ℕ) :
    extract p d (joint p d u v) = ∏ i, pairing p (d i) (u i) (v i) := by
  simp_rw [← Joint.recover]
  rw [extract, mixed, lost_size]
  simp [Joint.extract, Finset.prod_div_distrib]

theorem iterate (u : I → ℕ) (k : ℕ) (x y : Labels p d) :
    (block p d u ^ k) x y = if (advance p d u)^[k] x = y then 1 else 0 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]; split <;> simp_all
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply]
    simp only [entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ih]

/-- Repetition counts the prime only once, even when every face uses it. -/
theorem power_trace (u : I → ℕ) (k : ℕ) : (block p d u ^ (k+1)).trace = 1 := by
  obtain ⟨c,hc,_⟩ := fixed p d u
  have shift (x : Labels p d) (i : I) (r : ℕ) :
      (advance p d u)^[r] x i - c i = (p : Raw p (d i))^r * (x i - c i) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',pow_succ' (p : Raw p (d i)) r, mul_assoc, ← ih]
      have h := congrFun hc i
      change (p : Raw p (d i)) * (c i + u i) = c i at h
      change (p : Raw p (d i)) * (_ + ↑(u i)) - c i = _
      linear_combination h
  have uniq (x : Labels p d) (he : (advance p d u)^[k+1] x = x) : x = c := by
    funext i
    apply sub_eq_zero.mp
    apply (fixed_cell p (d i+1) k _).mp
    rw [← shift x i (k+1), he]
  rw [Matrix.trace, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [iterate, Function.iterate_fixed hc]
  · intro x _ hx
    rw [Matrix.diag_apply, iterate, ite_eq_right (mt (uniq x) hx)]

end
end Curvy.ReturnClasses.PrimeBlock
