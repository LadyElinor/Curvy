module

public import Curvy.ReturnClasses.JointDeterminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.PrimeFin

/-! # Simultaneous substitution at residual depth zero

Every row maps to zero. A rank-two factorization gives the full polynomial.
In the open strip the simultaneous factors tend to zero, and so does their
unordered product. The two separate exterior products use different domains.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Joint
open Polynomial Filter
open scoped Topology
noncomputable section

private theorem rank_two {I R : Type} [Fintype I] [DecidableEq I] [Zero I] [CommRing R]
    (x y : R) :
    (1 - x • (Matrix.of fun _ j : I => if j = 0 then (1 : R) else 0) -
      y • (Matrix.of fun i _ : I => if i = 0 then (1 : R) else 0)).det =
        1 - x - y + (1 - (Fintype.card I : R)) * x * y := by
  let A : Matrix I (Fin 2) R := Matrix.of fun i k =>
    if k = 0 then x else if i = 0 then y else 0
  let B : Matrix (Fin 2) I R := Matrix.of fun k j =>
    if k = 0 then (if j = 0 then 1 else 0) else 1
  have fac : x • (Matrix.of fun _ j : I => if j = 0 then (1 : R) else 0) +
      y • (Matrix.of fun i _ : I => if i = 0 then (1 : R) else 0) = A * B := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B, mul_ite]
  rw [sub_sub, fac, Matrix.det_one_sub_mul_comm, Matrix.det_fin_two]
  simp [Matrix.mul_apply, A, B, ite_mul]
  ring

theorem depth_zero (p : ℕ) [NeZero p] (u v : ℕ) :
    joint p 0 u v = 1 - C X - X + (1 - (p : ℤ[X][X])) * C X * X := by
  have hp : (p : Raw p 0) = 0 := by
    exact (congrArg (Nat.cast : ℕ → Raw p 0) (pow_one p).symm).trans (ZMod.natCast_self _)
  have eq (w : ℕ) :
      (raw p 0 w).map (fun a => C (C a)) =
        Matrix.of fun _ j : Raw p 0 => if j = 0 then (1 : ℤ[X][X]) else 0 := by
    ext i j
    simp [raw, hp, eq_comm]
  rw [joint, polynomial, eq, Matrix.transpose_map, eq]
  have h := rank_two (I := Raw p 0) (C (X : ℤ[X])) X
  rw [show Fintype.card (Raw p 0) = p by simp [Raw, Geometry.Cell]] at h
  exact h

/-- Evaluate both variables of the same determinant at once. -/
def simultaneous (p : ℕ) [NeZero p] (d u v : ℕ) (s : ℂ) : ℂ :=
  (joint p d u v).eval₂ (eval₂RingHom (Int.castRingHom ℂ) ((p : ℂ)^(-s))) ((p : ℂ)^(s-1))

theorem depth_zero_value (p : ℕ) [NeZero p] (u v : ℕ) (s : ℂ) :
    simultaneous p 0 u v s = (p : ℂ)⁻¹ - (p : ℂ)^(-s) - (p : ℂ)^(s-1) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have pair : (p : ℂ)^(-s) * (p : ℂ)^(s-1) = (p : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hp, show -s + (s-1) = -1 by ring,
      Complex.cpow_neg_one]
  simp only [simultaneous, depth_zero, eval₂_add, eval₂_mul, eval₂_sub, eval₂_one,
    eval₂_C, eval₂_X, coe_eval₂RingHom, eval₂_natCast]
  rw [mul_assoc, pair, sub_mul, one_mul, mul_inv_cancel₀ hp]
  ring

def factor (U V : Nat.Primes → ℕ) (s : ℂ) (q : Nat.Primes) : ℂ :=
  let _ : NeZero q.val := ⟨q.property.ne_zero⟩
  simultaneous q.val 0 (U q) (V q) s

private theorem prime_power_zero {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun q : Nat.Primes => (q.val : ℂ)^s) cofinite (𝓝 0) := by
  have hq : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop.comp hq)
  simp only [neg_neg, Function.comp_def] at ht
  simpa only [Complex.norm_natCast_cpow_of_re_ne_zero _ hs.ne, Function.comp_def] using ht

theorem factor_zero (U V : Nat.Primes → ℕ) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    Tendsto (factor U V s) cofinite (𝓝 0) := by
  have ht := ((prime_power_zero (s := -1) (by simp)).sub
    (prime_power_zero (s := -s) (by simpa))).sub
      (prime_power_zero (s := s-1) (by simpa [sub_neg] using hr))
  unfold factor
  simpa only [depth_zero_value, Complex.cpow_neg_one, sub_zero] using ht

private theorem hasProd_of_vanishing {I : Type} [Infinite I] {f : I → ℂ}
    (h : Tendsto f cofinite (𝓝 0)) : HasProd f 0 := by
  classical
  have hn := tendsto_zero_iff_norm_tendsto_zero.mp h
  have hb : {i | ¬ ‖f i‖ < 1}.Finite := hn.eventually (gt_mem_nhds zero_lt_one)
  let b := hb.toFinset
  change Tendsto (fun t : Finset I => ∏ i ∈ t, f i) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro δ hδ
  have hsmall := (hn.mul_const (∏ i ∈ b, ‖f i‖)).eventually
    (gt_mem_nhds (by simpa using hδ : 0 * (∏ i ∈ b, ‖f i‖) < δ))
  obtain ⟨q,hq,hqb⟩ := (hsmall.and b.finite_toSet.compl_mem_cofinite).exists
  filter_upwards [eventually_ge_atTop (insert q b)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_prod]
  have le : (∏ i ∈ t, ‖f i‖) ≤ ∏ i ∈ insert q b, ‖f i‖ := by
    refine Finset.prod_le_prod_of_subset_of_le_one₀ ht (fun _ _ => norm_nonneg _) ?_
    intro i _ hi
    have hi' : i ∉ b := fun e => hi (Finset.mem_insert_of_mem e)
    have : ‖f i‖ < 1 := by simpa [b] using hi'
    exact this.le
  rw [Finset.prod_insert (show q ∉ b from hqb)] at le
  exact le.trans_lt hq

/-- Finite partial products converge to zero even with arbitrary prime-dependent marks. -/
theorem product_zero (U V : Nat.Primes → ℕ) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    HasProd (factor U V s) 0 :=
  hasProd_of_vanishing (factor_zero U V hl hr)

end
end Curvy.ReturnClasses.Joint
