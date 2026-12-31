module

public import Curvy.FiniteContour
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives

/-! # Local logarithmic derivative estimates by removing zeros -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology Metric Set ZeroTail
noncomputable section

theorem zero_free_bound {F : ℂ → ℂ} (hd : Differentiable ℂ F) (h0 : F 0 = 1)
    {T M : ℝ} (ht : 1 ≤ T) (hm : 0 < M)
    (hb : ∀ z : ℂ, ‖z‖ = 12*T → ‖F z‖ ≤ Real.exp M)
    (hn : ∀ z : ℂ, ‖z‖ < 4*T → F z ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ 2*T) :
    ‖logDeriv F z‖ ≤ 6*M := by
  have hp : 0 < T := by linarith
  have hL : DifferentiableOn ℂ (logDeriv F) (ball 0 (4*T)) := by
    intro w hw
    exact ((hd.analyticAt w).deriv.differentiableAt.div (hd w)
      (hn w (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  obtain ⟨H, he, hH⟩ := hL.isExactOn_ball.with_val_at 0 0
  have hD : DifferentiableOn ℂ H (ball 0 (4*T)) :=
    fun w hw => (hH w hw).differentiableAt.differentiableWithinAt
  have hc (w : ℂ) (hw : w ∈ ball (0 : ℂ) (4*T)) :
      HasDerivAt (fun s => F s * exp (-H s)) 0 w := by
    have h := (hd w).hasDerivAt.mul (hH w hw).neg.cexp
    have hne := hn w (mem_ball_zero_iff.mp hw)
    convert h using 1
    rw [logDeriv_apply]
    field_simp
    ring
  have hreal : MapsTo H (ball 0 (4*T)) {s | s.re ≤ M} := by
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (4*T)).isPreconnected
      (fun s hs => (hc s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hc s hs).deriv) hw (mem_ball_self (by positivity))
    simp only [h0, he, neg_zero, exp_zero, one_mul, exp_neg] at h
    have eq : F w = exp (H w) := (mul_inv_eq_one₀ (exp_ne_zero _)).mp h
    change (H w).re ≤ M
    rw [← Real.exp_le_exp, ← norm_exp, ← eq]
    apply norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 12*T))
      hd.diffContOnCl
    · rw [frontier_ball _ (by positivity : (12:ℝ)*T ≠ 0)]
      exact fun x hx => hb _ (mem_sphere_zero_iff_norm.mp hx)
    · exact subset_closure (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw]))
  have hs : closedBall z 1 ⊆ ball (0 : ℂ) (4*T) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add w z]
  have hle := norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
    (C := 6*M) zero_lt_one (hD.diffContOnCl_ball hs) (by
      intro w hw
      have he' : ‖w‖ ≤ 3*T := by
        rw [mem_sphere, dist_eq_norm] at hw
        linarith [norm_le_norm_sub_add w z]
      refine (borelCaratheodory_zero hm hD hreal (by positivity)
        (hs (sphere_subset_closedBall hw)) he).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 4*T - ‖w‖)]
      nlinarith [mul_le_mul_of_nonneg_left he' hm.le])
  rwa [(hH z (mem_ball_zero_iff.mpr (by linarith))).deriv, div_one] at hle

private def factor (p : ℂ) (m : ℕ) (z : ℂ) := ((-p)^m)⁻¹ * (z-p)^m

private theorem factor_ne {p z : ℂ} (h : p ≠ 0) (hz : z ≠ p) (m : ℕ) :
    factor p m z ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h))) (pow_ne_zero _ (sub_ne_zero.mpr hz))

private theorem divide_zero {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    {p : ℂ} (hp : p ≠ 0) {m : ℕ} (hm : analyticOrderAt F p = m) (hz : F p = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G p ≠ 0 ∧ F = factor p m * G := by
  obtain ⟨H, hh, hn, he⟩ := (hd.analyticAt p).analyticOrderAt_eq_natCast.mp hm
  classical
  let G := fun z => if z = p then (-p)^m * H z else F z / factor p m z
  have hn' := pow_ne_zero m (neg_ne_zero.mpr hp)
  refine ⟨G, ?_, by simp [G, hn, hn'], ?_⟩
  · intro z
    by_cases h : z = p
    · subst z
      apply (hh.differentiableAt.const_mul ((-p)^m)).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      by_cases hw' : w = p
      · simp [G, hw']
      rw [show G w = F w / factor p m w by simp [G, hw'], div_eq_iff (factor_ne hp hw' m),
        hw, smul_eq_mul, factor]
      field_simp
    · have hf : Differentiable ℂ (factor p m) := by unfold factor; fun_prop
      apply ((hd z).div (hf z) (factor_ne hp h m)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds h] with w hw
      simp [G, hw]
  · funext z
    by_cases h : z = p
    · subst z
      have hmp : m ≠ 0 := fun e => (hd.analyticAt p).analyticOrderAt_ne_zero.mpr hz
        (by simp [hm, e])
      simp [hz, factor, hmp]
    · simp [G, h, mul_div_cancel₀ _ (factor_ne hp h m)]

/-- Removing an injectively indexed finite family with prescribed orders. -/
theorem disk_estimate_of_orders {ι : Type*} (loc : ι → ℂ)
    (inj : Function.Injective loc) (mult : ι → ℕ) {F : ℂ → ℂ} (hd : Differentiable ℂ F) (h0 : F 0 = 1)
    {T M : ℝ} (ht : 1 ≤ T) (hm : 0 < M)
    (hb : ∀ z : ℂ, ‖z‖ = 12*T → ‖F z‖ ≤ Real.exp M)
    (s : Finset ι)
    (hi : ∀ p ∈ s, ‖(loc p)‖ ≤ 5*T ∧ F (loc p) = 0 ∧
      analyticOrderAt F (loc p) = (mult p : ℕ∞))
    (hn : ∀ w : ℂ, ‖w‖ < 4*T → F w = 0 → ∃ p ∈ s, w = (loc p))
    {z : ℂ} (hz : ‖z‖ ≤ 2*T) (hz' : ∀ p ∈ s, z ≠ (loc p)) :
    ‖logDeriv F z‖ ≤ 6*M + ∑ p ∈ s, (mult p : ℝ) / ‖z-(loc p)‖ := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact zero_free_bound hd h0 ht hm hb (fun w hw h => by simpa using hn w hw h) hz
  | @insert p s hps ih =>
    obtain ⟨hp,hf,ho⟩ := hi p (by simp)
    have hp0 : (loc p) ≠ 0 := fun e => by rw [e, h0] at hf; exact one_ne_zero hf
    let m := mult p
    obtain ⟨G,hg,hgp,hfg⟩ := divide_zero hd hp0 ho hf
    have hfac : Differentiable ℂ (factor (loc p) m) := by unfold factor; fun_prop
    have eq (w : ℂ) : F w = factor (loc p) m w * G w := congrFun hfg w
    have hg0 : G 0 = 1 := by
      rw [eq] at h0
      simpa [factor, hp0] using h0
    have hgb (w : ℂ) (hw : ‖w‖ = 12*T) : ‖G w‖ ≤ Real.exp M := by
      have hh := hb w hw
      rw [eq, norm_mul] at hh
      apply le_trans _ hh
      apply le_mul_of_one_le_left (norm_nonneg _)
      rw [factor, norm_mul, norm_inv, norm_pow, norm_neg, norm_pow,
        ← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_le_norm_sub_add w (loc p)]) _
    have hgi : ∀ q ∈ s, ‖(loc q)‖ ≤ 5*T ∧ G (loc q) = 0 ∧
        analyticOrderAt G (loc q) = (mult q : ℕ∞) := by
      intro q hq
      have hne := factor_ne hp0 (show (loc q) ≠ (loc p) from
        fun e => hps ((show q = p from inj e) ▸ hq)) m
      obtain ⟨h1,h2,h3⟩ := hi q (by simp [hq])
      rw [eq] at h2
      have h4 : analyticOrderAt F (loc q) = analyticOrderAt G (loc q) := by
        rw [show F = factor (loc p) m * G from hfg, analyticOrderAt_mul (hfac.analyticAt _)
          (hg.analyticAt _), analyticOrderAt_eq_zero.mpr (Or.inr hne), zero_add]
      exact ⟨h1,(mul_eq_zero.mp h2).resolve_left hne,h4.symm.trans h3⟩
    have hgn : ∀ w : ℂ, ‖w‖ < 4*T → G w = 0 → ∃ q ∈ s, w = (loc q) := by
      intro w hw he
      obtain ⟨q, hq, rfl⟩ := hn w hw (by rw [eq, he, mul_zero])
      exact ⟨q, (Finset.mem_insert.mp hq).resolve_left (by rintro rfl; contradiction), rfl⟩
    have hrec := ih hg hg0 hgb hgi hgn (fun q hq => hz' q (by simp [hq]))
    have hzp := hz' p (by simp)
    have hgz : G z ≠ 0 := by
      intro h
      obtain ⟨q,hq,he⟩ := hgn z (by linarith) h
      exact hz' q (by simp [hq]) he
    have he : logDeriv F z = m * (z-(loc p))⁻¹ + logDeriv G z := by
      rw [show F = fun w => factor (loc p) m w * G w from hfg,
        logDeriv_fun_mul z (factor_ne hp0 hzp m) hgz (hfac z) (hg z)]
      unfold factor
      have h := (hasDerivAt_id' z).sub_const (loc p)
      rw [logDeriv_const_mul _ _ (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hp0))),
        logDeriv_fun_pow h.differentiableAt, logDeriv_apply (fun w => w-(loc p)), h.deriv, one_div]
    rw [he, Finset.sum_insert hps]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_natCast, norm_inv, ← div_eq_mul_inv]
    unfold m
    change (mult p : ℝ) / _ + _ ≤ _
    linarith

theorem disk_estimate {F : ℂ → ℂ} (hd : Differentiable ℂ F) (h0 : F 0 = 1)
    {T M : ℝ} (ht : 1 ≤ T) (hm : 0 < M)
    (hb : ∀ z : ℂ, ‖z‖ = 12*T → ‖F z‖ ≤ Real.exp M)
    (s : Finset ZeroTail.Zero)
    (hi : ∀ p ∈ s, ‖p.val‖ ≤ 5*T ∧ F p.val = 0 ∧
      analyticOrderAt F p.val = (analyticOrderNatAt riemannZeta p.val : ℕ∞))
    (hn : ∀ w : ℂ, ‖w‖ < 4*T → F w = 0 → ∃ p ∈ s, w = p.val)
    {z : ℂ} (hz : ‖z‖ ≤ 2*T) (hz' : ∀ p ∈ s, z ≠ p.val) :
    ‖logDeriv F z‖ ≤ 6*M + ∑ p ∈ s, order p / ‖z-p.val‖ := by
  exact disk_estimate_of_orders (fun p : ZeroTail.Zero => p.val) Subtype.val_injective
    (fun p => analyticOrderNatAt riemannZeta p.val) hd h0 ht hm hb s hi hn hz hz'

end
end Curvy.Contour
