module

public import Curvy.Frobenius.Trace
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-! # The logarithmic derivative of the full exterior product

A finite collection of inverse determinants is uniformly Lipschitz at
the origin. Bound their deviations from one by a single summable
majorant on each smaller right half-plane. Reflection handles the left.
-/

@[expose] public section
namespace Curvy.Frobenius.Circle
open Matrix Complex Descent Filter PacketPrimeTrace
open scoped Topology
noncomputable section

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Finite G]
variable (S : Circle G ι) (D : Levels)

private theorem near_zero (B : Matrix ι ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℂ in 𝓝 0, ‖(det (1 - t • B))⁻¹ - 1‖ ≤ C * ‖t‖ := by
  have hd : DifferentiableAt ℂ (fun t : ℂ => (det (1 - t • B))⁻¹) 0 := by
    apply DifferentiableAt.inv _ (by simp)
    simp only [Matrix.det_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_nonneg
  exact ⟨C,hC,by simpa using h.bound⟩

theorem uniform_right {σ : ℝ} (hσ : 1 < σ) :
    MultipliableLocallyUniformlyOn (fun p => S.rightFactor p (D p)) {s : ℂ | σ < s.re} := by
  classical
  let := Fintype.ofFinite G
  let B : Option G → Matrix ι ι ℂ := fun a => a.elim 0 S.rep
  choose C hC hnear using fun a => near_zero (B a)
  let z := fun p : Nat.Primes => ‖(p.val : ℂ)^(-(σ : ℂ))‖
  have hz : Summable z :=
    (summable_riemannZetaSummand (s := (σ : ℂ)) (by simpa)).subtype Nat.Prime
  have small : ∀ᶠ p in cofinite, ∀ a, ∀ t : ℂ, ‖t‖ ≤ z p →
      ‖(det (1 - t • B a))⁻¹ - 1‖ ≤ C a * ‖t‖ := by
    rw [eventually_all]
    intro a
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hnear a)
    filter_upwards [hz.tendsto_cofinite_zero.eventually_lt_const hε] with p hp t ht
    exact he (by simpa using ht.trans_lt hp)
  have h := (hz.mul_left (∑ a, C a)).multipliableLocallyUniformlyOn_one_add
    (f := fun p s => S.rightFactor p (D p) s - 1)
    (isOpen_lt (continuous_const (y := σ)) continuous_re) (by
      filter_upwards [small] with p hp s hs
      have hle : ‖(p.val : ℂ)^(-s)‖ ≤ z p :=
        norm_natCast_cpow_le_norm_natCast_cpow_of_pos p.property.pos
          (by simpa using (show σ < s.re from hs).le)
      rw [rightFactor, det_right, euler]
      exact (hp (S.frob p) _ hle).trans
        (mul_le_mul (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ _))
          hle (norm_nonneg _) (Finset.sum_nonneg fun a _ => hC a))) (by
      intro p
      refine ContinuousOn.sub ?_ continuousOn_const
      intro s hs
      exact (S.right_log p D (lt_trans (zero_lt_one.trans hσ) hs)).1.continuousAt.continuousWithinAt)
  simpa only [add_sub_cancel] using h

theorem right_global {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (fun z => ∏' p, S.rightFactor p (D p) z) s ∧
      HasSum (S.rightReturn D s) (logDeriv (fun z => ∏' p, S.rightFactor p (D p) z) s) := by
  obtain ⟨σ,hσ,hx⟩ := exists_between hs
  have ho : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const continuous_re
  have hm := S.uniform_right D hσ
  have hd (p : Nat.Primes) : DifferentiableOn ℂ (S.rightFactor p (D p)) {z : ℂ | σ < z.re} :=
    fun z hz => (S.right_log p D (lt_trans (zero_lt_one.trans hσ) hz)).1.differentiableWithinAt
  have hn (p : Nat.Primes) : S.rightFactor p (D p) s ≠ 0 := by
    have he := congrArg Matrix.det
      (S.resolvent_summable p (zero_lt_one.trans hs)).one_sub_mul_tsum_pow
    rw [Matrix.det_mul, Matrix.det_one] at he
    rw [rightFactor, det_right]
    exact inv_ne_zero (left_ne_zero_of_mul_eq_one he)
  have H := S.right_log_series D hs
  constructor
  · refine DifferentiableOn.differentiableAt ?_ (ho.mem_nhds hx)
    exact hm.hasProdLocallyUniformlyOn.differentiableOn
      (.of_forall fun _ => by simpa [Finset.prod_fn] using
        DifferentiableOn.finsetProd (fun i _ => hd i)) ho
  · rw [logDeriv_tprod_eq_tsum ho hx hn hd H.summable hm (S.right_product D hs).2, H.tsum_eq]
    exact S.right_series D hs

theorem left_global {s : ℂ} (hs : s.re < 0) :
    DifferentiableAt ℂ (fun z => ∏' p, S.leftFactor p (D p) z) s ∧
      HasSum (S.leftReturn D s) (logDeriv (fun z => ∏' p, S.leftFactor p (D p) z) s) := by
  have h := S.dual.right_global D (s := 1-s) (by simp; linarith)
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  simp only [left_reflection, funext (S.reflect D s)]
  refine ⟨h.1.comp s hd.differentiableAt, ?_⟩
  rw [logDeriv_fun_comp (f := fun z => ∏' p, S.dual.rightFactor p (D p) z)
    (g := fun z => 1-z) h.1 hd.differentiableAt, hd.deriv, mul_neg_one]
  exact h.2.neg

end
end Curvy.Frobenius.Circle
