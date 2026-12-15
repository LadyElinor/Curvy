module

public import Curvy.PrimeWindow.Disks

/-! # The one-sided window criterion

A pole contributes a geometric progression to the Taylor coefficients.
The real comparison and the holomorphic remainder have larger disks, so
their coefficients are eventually smaller at *every* index. This avoids
both a global sign hypothesis and any bound between the good windows.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Complex Metric Set Filter Topology MeasureTheory
noncomputable section

/-- Local requirements for applying the window argument to the zeta zeros. -/
structure Transform (g : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  eq : ∀ s : ℂ, 5 < s.re → laplace g s = F s
  regular : ∀ s : ℂ, 0 < s.re → riemannZeta s ≠ 0 → AnalyticAt ℂ F s
  pole : ∀ p : ℂ, 0 < p.re → p.re < 1 → riemannZeta p = 0 →
    ∃ (c : ℂ) (H : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ H p ∧
      ∀ᶠ t in 𝓝 p, t ≠ p → F t = H t + c/(t-p)

private theorem pole_deriv (b c : ℂ) (k : ℕ) {z : ℂ} (hz : b ≠ z) :
    iteratedDeriv k (fun t => c/(b-t)) z = k.factorial*c/(b-z)^(k+1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (fun t => c/(b-t)) =ᶠ[𝓝 z]
        (fun t => k.factorial*c/(b-t)^(k+1)) := by
      filter_upwards [eventually_ne_nhds hz.symm] with t ht using ih ht.symm
    have hn := sub_ne_zero.mpr hz
    have hd := (hasDerivAt_const z ((k.factorial:ℂ)*c)).div
      (((hasDerivAt_id' z).const_sub b).pow (k+1)) (pow_ne_zero _ hn)
    rw [iteratedDeriv_succ, he.deriv_eq]
    refine hd.deriv.trans ?_
    simp only [Pi.pow_apply, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

private theorem pole_norm {b : ℂ} (hb : 0 < ‖b‖) (c : ℂ) (k : ℕ) :
    ‖Disk.coeff (fun z => c/(b-z)) k‖ = ‖c‖/‖b‖ * ‖b‖⁻¹ ^ k := by
  rw [Disk.coeff, pole_deriv b c k (norm_pos_iff.mp hb), sub_zero, norm_div,
    norm_div, norm_mul, norm_pow, Complex.norm_natCast, pow_succ,inv_pow]
  have hf : 0 < (k.factorial : ℝ) := by positivity
  field_simp

private theorem smaller {d r δ : ℝ} (hd : 0 < d) (hr : d < r) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * r⁻¹ ^ k < δ * d⁻¹ ^ k := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hd).mpr hr)
  filter_upwards [ht.eventually (eventually_gt_atTop (C/δ))] with k hk
  have hp := hd.trans hr
  rw [div_pow] at hk
  rw [inv_pow,inv_pow]
  field_simp at hk ⊢
  linarith

variable {g : ℝ → ℝ} {F : ℂ → ℂ} {w p : ℂ} {θ β : ℝ}

private theorem small_coeff {f : ℂ → ℂ} {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 d)) :
    ∀ᶠ n in atTop, ‖Disk.coeff f n‖ < δ * d⁻¹ ^ n := by
  obtain ⟨r,hr,h⟩ := larger_disk hd hf
  obtain ⟨C,hC⟩ := Disk.coeff_bound (hd.trans hr) h
  filter_upwards [smaller hd hr hδ C] with k hk using (hC k).trans_lt hk

private theorem split (hF : Transform g F) (hb : 0 < β) (hi : Isolated β w p) :
    ∃ (c : ℂ) (A : ℂ → ℂ), c ≠ 0 ∧ AnalyticOnNhd ℂ A (closedBall 0 ‖w-p‖) ∧
      ∀ k, Disk.coeff (fun z => F (w-z)) k =
        Disk.coeff A k + Disk.coeff (fun z => c/((w-p)-z)) k := by
  obtain ⟨c,H,hc,hH,he⟩ := hF.pole p (hb.trans hi.strip.1) hi.strip.2 hi.zero
  classical
  let B (t : ℂ) := if t = p then H p else F t - c/(t-p)
  have hp : AnalyticAt ℂ B p := by
    apply hH.congr
    filter_upwards [he] with t ht
    by_cases hn : t = p
    · simp [B,hn]
    · simp [B,hn,ht hn]
  let A (z : ℂ) := B (w-z)
  have ha : AnalyticOnNhd ℂ A (closedBall 0 ‖w-p‖) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hr : 0 < (w-z).re := by
      rw [sub_re]; linarith [hi.gap, Complex.re_le_norm z]
    have hB : AnalyticAt ℂ B (w-z) := by
      by_cases hn : w-z = p
      · rwa [hn]
      have hne : riemannZeta (w-z) ≠ 0 := fun h =>
        hn (by rw [hi.unique z hz h]; ring)
      apply ((hF.regular _ hr hne).sub (analyticAt_const (v := c) |>.div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn))).congr
      filter_upwards [eventually_ne_nhds hn] with t ht
      simp [B,ht]
    exact hB.comp (analyticAt_const.sub analyticAt_id)
  refine ⟨c,A,hc,ha,fun k => ?_⟩
  have heq : (fun z => F (w-z)) =ᶠ[𝓝 0] (fun z => A z + c/((w-p)-z)) := by
    filter_upwards [eventually_ne_nhds (norm_pos_iff.mp hi.pos).symm] with t ht
    have hn : w-t ≠ p := fun h => ht (by rw [← h]; ring)
    simp [A,B,hn, show w-t-p = w-p-t by ring]
  have hh : AnalyticAt ℂ (fun z => c/((w-p)-z)) 0 :=
    analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (by simpa using norm_pos_iff.mp hi.pos)
  rw [Disk.coeff_congr heq, Disk.coeff, iteratedDeriv_fun_add
    (ha _ (mem_closedBall_self hi.pos.le)).contDiffAt hh.contDiffAt, add_div]
  rfl

private theorem coeff_transform (hF : Transform g F) (hw : 5 < w.re) :
    Disk.coeff (fun z => laplace g (w-z)) = Disk.coeff (fun z => F (w-z)) := by
  apply Disk.coeff_congr
  have hc : Continuous (fun z => (w-z).re) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa : 5 < (w-0).re))]
    with z hz using hF.eq _ hz

/-- A zero to the right of θ forces a violation in every sufficiently
late logarithmic interval. No assumption about where other zeros lie. -/
theorem eventually_violation (hg : Growth g) (hF : Transform g F)
    (hθ : 0 < θ) (hgap : θ < β) (hb : β < 1)
    {u : ℂ} (hu : riemannZeta u = 0) (h : β < u.re) :
    ∀ᶠ U : ℝ in atTop, ∃ t ∈ Icc U (3*U/2), Real.exp (θ*t) < g t := by
  obtain ⟨w,p,hi⟩ := isolate (hθ.trans hgap) hu h
  obtain ⟨c,A,hc,ha,he⟩ := split hF (hθ.trans hgap) hi
  let R (z : ℂ) := F ((w.re:ℂ)-z)
  have hr : AnalyticOnNhd ℂ R (closedBall 0 ‖w-p‖) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hl : 0 < ((w.re:ℂ)-z).re := by
      rw [sub_re,ofReal_re]; linarith [hi.gap, Complex.re_le_norm z]
    exact (hF.regular _ hl (hi.free z hz)).comp (analyticAt_const.sub analyticAt_id)
  let δ := ‖c‖/‖w-p‖/3
  have hδ : 0 < δ := div_pos (div_pos (norm_pos_iff.mpr hc) hi.pos) (by norm_num)
  let L := 12 * (∫ t in Ioi (0:ℝ), Real.exp (-(β-θ)*t))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((small_coeff hi.pos hδ ha).and
    ((small_coeff hi.pos hδ hr).and (smaller hi.pos hi.gap hδ L)))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N:ℝ)] with U hU hNU
  by_contra! hw
  let k := index w.re U
  have hk : N ≤ k := by exact_mod_cast hNU.trans (indices hi.big hU).1
  obtain ⟨hA,hR,hL⟩ := hN k hk
  have hh := window_coeff hg hi.big hU hθ hgap hb hw
  have hw' : 5 < w.re := by linarith [hi.big]
  change ‖Disk.coeff _ k‖ + (Disk.coeff _ k).re ≤ L * _ at hh
  rw [coeff_transform hF hw', coeff_transform hF (w := (w.re:ℂ)) hw', he] at hh
  let v := Disk.coeff (fun z => c/((w-p)-z)) k
  have hv : ‖v‖ = ‖c‖/‖w-p‖ * ‖w-p‖⁻¹ ^ k := pole_norm hi.pos _ _
  have hn := norm_sub_le (Disk.coeff A k + v) (Disk.coeff A k)
  rw [add_sub_cancel_left] at hn
  change ‖Disk.coeff A k + v‖ + (Disk.coeff R k).re ≤ _ at hh
  have hn' := Complex.re_le_norm (-Disk.coeff R k)
  rw [neg_re,norm_neg] at hn'
  unfold δ at hA hR hL
  linarith only [hA,hR,hL,hh,hn,hn',hv]

end
end Curvy.PrimeWindow
