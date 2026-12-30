module

public import Curvy.Frobenius.Exterior
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Instances.Matrix

/-! # The logarithmic derivatives of the represented local determinants

For a finite group the powers of every included Frobenius matrix take
only finitely many values. This controls the resolvent series in any
basis. At a fixed parameter, factor out the invertible pencil and
differentiate the remaining determinant at the identity.
-/

@[expose] public section
namespace Curvy.Frobenius
open Matrix Complex Descent
open scoped Polynomial
noncomputable section

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_linearization (B : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => det (1 + t • B)) (trace B) 0 := by
  let Q := det (1 + (Polynomial.X : ℂ[X]) • B.map Polynomial.C)
  have e : (fun t : ℂ => det (1 + t • B)) = fun t => Q.eval t := by
    funext t
    dsimp only [Q]
    rw [eval_det, matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite]
    exact mul_comm _ _
  rw [e, ← Matrix.derivative_det_one_add_X_smul]
  exact Q.hasDerivAt 0

namespace Circle

variable [Group G] (S : Circle G ι) (p : Nat.Primes)

open scoped Matrix.Norms.Elementwise in
theorem resolvent_summable [Finite G] {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ => (((p.val : ℂ)^(-s)) • S.localMatrix p) ^ m) := by
  obtain ⟨C, hC⟩ :=
    (((Set.finite_range S.rep).insert 0).image (fun A => ‖A‖)).bddAbove
  apply ((summable_geometric_of_lt_one (norm_nonneg _) (norm_parameter p hs)).mul_right C).of_norm_bounded
  intro m
  rw [smul_pow, norm_smul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hC
  refine ⟨S.localMatrix p ^ m, ?_, rfl⟩
  cases h : S.frob p with
  | some g =>
    exact Set.mem_insert_of_mem _ ⟨g ^ m, by simp [localMatrix, h]⟩
  | none =>
    cases m with
    | zero => exact Set.mem_insert_of_mem _ ⟨1, by simp⟩
    | succ k => simp [localMatrix, h]

private theorem differentiate (s : ℂ) (P : Matrix ι ι ℂ)
    (hP : (1 - (p.val : ℂ)^(-s) • S.localMatrix p) * P = 1) :
    HasDerivAt (fun z => S.euler p ((p.val : ℂ)^(-z)))
      (S.euler p ((p.val : ℂ)^(-s)) *
        (trace (P * ((p.val : ℂ)^(-s) • S.localMatrix p)) * log p.val)) s := by
  let M := (p.val : ℂ)^(-s) • S.localMatrix p
  let u := fun z : ℂ => 1 - (p.val : ℂ)^(s-z)
  have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hu : HasDerivAt u (log p.val) s := by
    simpa [u] using (((hasDerivAt_id' s).const_sub s).const_cpow (Or.inl hp)).const_sub 1
  have hd : HasDerivAt (fun t : ℂ => det (1 + t • (P * M))) (trace (P * M)) (u s) := by
    rw [show u s = 0 by simp [u]]
    exact det_linearization _
  have ident (z : ℂ) : S.euler p ((p.val : ℂ)^(-z)) =
      S.euler p ((p.val : ℂ)^(-s)) * det (1 + u z • (P * M)) := by
    change det _ = det (1 - M) * _
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc]
    change (1 - M) * P = 1 at hP
    rw [hP, Matrix.one_mul]
    have he : M - u z • M = (p.val : ℂ)^(-z) • S.localMatrix p := by
      unfold u
      rw [sub_smul, one_smul, sub_sub_cancel]
      unfold M
      rw [smul_smul, ← cpow_add _ _ hp, show s-z + -s = -z by ring]
    rw [← he]
    congr 1
    abel
  rw [funext ident]
  exact (hd.comp s hu).const_mul _

local instance (q : Nat.Primes) : NeZero q.val := ⟨q.property.ne_zero⟩

/-- The matrix determinant, before eliminating any transient cells. -/
def rightFactor (d : ℕ) (s : ℂ) := (S.rightPencil p d s).det⁻¹
def leftFactor (d : ℕ) (s : ℂ) := (S.leftPencil p d s).det⁻¹

theorem left_reflection (d : ℕ) (s : ℂ) :
    S.leftFactor p d s = S.dual.rightFactor p d (1-s) := by
  rw [leftFactor, rightFactor, det_left, det_right]

variable [Finite G] (D : Levels)

/-- The local inverse determinant has a summable deviation from one
on the right. A single bound works over all the finitely many labels. -/
theorem summable_deviation {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q => ‖S.rightFactor q (D q) s - 1‖) := by
  classical
  let := Fintype.ofFinite G
  let z := fun q : Nat.Primes => (q.val : ℂ)^(-s)
  have hz : Summable z := summable_norm_iff.mp
    ((summable_riemannZetaSummand hs).subtype Nat.Prime)
  let F := fun (a : Option G) (t : ℂ) => (det (1 + t • -(a.elim 0 S.rep)))⁻¹
  have hf (a : Option G) : Summable (fun q => ‖F a (z q) - 1‖) := by
    have hd : DifferentiableAt ℂ (F a) 0 :=
      (det_linearization (-(a.elim 0 S.rep))).differentiableAt.inv (by simp)
    have h0 : F a 0 = 1 := by simp [F]
    apply Summable.norm
    apply summable_of_isBigO' hz
    simpa only [Function.comp_def, h0, sub_zero] using
      hd.isBigO_sub.comp_tendsto hz.tendsto_cofinite_zero
  have ht : Summable (fun q => ∑ a : Option G, ‖F a (z q) - 1‖) :=
    summable_sum (fun a _ => hf a)
  apply ht.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  have hr : S.rightFactor q (D q) s = F (S.frob q) (z q) := by
    rw [rightFactor, det_right]
    simp only [F, euler, localMatrix, z, smul_neg, sub_eq_add_neg]
  rw [hr]
  exact Finset.single_le_sum (f := fun a => ‖F a (z q) - 1‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (S.frob q))

theorem right_product {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun q => S.rightFactor q (D q) s) ∧
      (∏' q, S.rightFactor q (D q) s) ≠ 0 := by
  have h := S.summable_deviation D hs
  have hn (q : Nat.Primes) : 1 + (S.rightFactor q (D q) s - 1) ≠ 0 := by
    have he := congrArg Matrix.det
      (S.resolvent_summable q (zero_lt_one.trans hs)).one_sub_mul_tsum_pow
    rw [Matrix.det_mul, Matrix.det_one] at he
    rw [add_sub_cancel, rightFactor, det_right]
    exact inv_ne_zero (left_ne_zero_of_mul_eq_one he)
  simpa only [add_sub_cancel] using
    And.intro (multipliable_one_add_of_summable h) (tprod_one_add_ne_zero_of_summable hn h)

theorem left_product {s : ℂ} (hs : s.re < 0) :
    Multipliable (fun q => S.leftFactor q (D q) s) ∧
      (∏' q, S.leftFactor q (D q) s) ≠ 0 := by
  simp only [left_reflection]
  exact S.dual.right_product D (by simp; linarith)

theorem right_log {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (S.rightFactor p (D p)) s ∧
    HasSum (fun k => S.rightReturn D s (p,k)) (logDeriv (S.rightFactor p (D p)) s) := by
  let M := (p.val : ℂ)^(-s) • S.localMatrix p
  let P := ∑' m : ℕ, M ^ m
  have hsum : Summable (fun m : ℕ => M ^ m) := S.resolvent_summable p hs
  have hP : (1 - M) * P = 1 := hsum.one_sub_mul_tsum_pow
  have hn : S.euler p ((p.val : ℂ)^(-s)) ≠ 0 := by
    have he := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_one] at he
    exact left_ne_zero_of_mul_eq_one he
  have hF : HasDerivAt (S.rightFactor p (D p))
      (-(S.euler p ((p.val : ℂ)^(-s)) * (trace (P * M) * log p.val)) /
        S.euler p ((p.val : ℂ)^(-s)) ^ 2) s := by
    unfold rightFactor
    simp only [det_right]
    exact (S.differentiate p s P hP).inv hn
  refine ⟨hF.differentiableAt, ?_⟩
  have hterm : (fun k => S.rightReturn D s (p,k)) =
      fun k : ℕ => -log (p.val : ℂ) * trace ((M ^ k) * M) := by
    funext k
    rw [right_factor, forward_value, ← pow_succ]
    simp only [M, smul_pow, trace_smul, smul_eq_mul, character]
    ring
  rw [hterm, logDeriv_apply, hF.deriv, rightFactor, det_right]
  have h := (hsum.hasSum.mul_right M).matrix_trace.mul_left (-log (p.val : ℂ))
  convert h using 1
  change _ = -log (p.val : ℂ) * trace (P * M)
  field_simp

theorem left_log {s : ℂ} (hs : s.re < 1) :
    HasSum (fun k => S.leftReturn D s (p,k)) (logDeriv (S.leftFactor p (D p)) s) := by
  have h := S.dual.right_log p D (s := 1-s) (by simp; linarith)
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  rw [funext (S.left_reflection p (D p))]
  simp only [reflect]
  rw [logDeriv_fun_comp (f := S.dual.rightFactor p (D p)) (g := fun z => 1-z)
    h.1 hd.differentiableAt, hd.deriv, mul_neg_one]
  exact h.2.neg

end Circle
end
end Curvy.Frobenius
