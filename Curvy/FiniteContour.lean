module

public import Curvy.RectangleResidues
public import Curvy.VerticalComparison

/-! # The finite explicit formula on rectangles avoiding zeta zeros -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set SpectralTransform ZeroTail
open scoped Real ContDiff
noncomputable section

theorem log_principal {F : ℂ → ℂ} {p : ℂ} (ha : AnalyticAt ℂ F p)
    (hn : analyticOrderAt F p ≠ ⊤) :
    principal (logDeriv F) p (analyticOrderNatAt F p) := by
  obtain ⟨G,hg,hne,he⟩ := ha.analyticOrderAt_ne_top.mp hn
  simp only [smul_eq_mul] at he
  refine ⟨logDeriv G, hg.deriv.differentiableAt.div hg.differentiableAt hne, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (logDeriv_congr_nhds he),
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne),
    self_mem_nhdsWithin] with z hz ho hne' hp
  have hd := (hasDerivAt_id' z).sub_const p
  rw [hz, logDeriv_fun_mul (f := fun t => (t-p)^analyticOrderNatAt F p) (g := G) z (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ p from hp)))
    hne' (hd.differentiableAt.pow _) ho.differentiableAt, logDeriv_fun_pow hd.differentiableAt,
    logDeriv_apply (fun t => t-p), hd.deriv, one_div, kernel, add_comm]

theorem principal_weight {F H : ℂ → ℂ} {p c : ℂ} (hf : principal F p c)
    (hh : AnalyticAt ℂ H p) : principal (fun z => F z * H z) p (c * H p) := by
  obtain ⟨G,hg,he⟩ := hf
  refine ⟨fun z => G z * H z + c * dslope H p z,
    (hg.mul hh.differentiableAt).add (((hh.dslope p).differentiableAt).const_mul c), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hn
  rw [hz, dslope_of_ne H (show z ≠ p from hn), slope_def_field, kernel, div_eq_mul_inv]
  ring

theorem regular_zero_strip {s : ℂ} (hz : regular s = 0) :
    riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have h (w : ℂ) (hw : regular w = 0) (hp : 0 < w.re) : riemannZeta w = 0 := by
    have h0 : w ≠ 0 := fun e => by simp [e] at hp
    have h1 : w ≠ 1 := by intro e; simp [e, regular] at hw
    have he : completedRiemannZeta w = regular w / (w * (w-1)) := by
      rw [completedRiemannZeta_eq, regular, show 1-w = -(w-1) by ring]
      have := sub_ne_zero.mpr h1
      field_simp
      ring
    rw [riemannZeta_def_of_ne_zero h0, he, hw, zero_div, zero_div]
  have hp : 0 < s.re := by
    by_contra! hle
    have hu : 1 ≤ (1-s).re := by simp [hle]
    have he : regular (1-s) = regular s := by
      rw [regular, regular, completedRiemannZeta₀_one_sub]; ring
    exact riemannZeta_ne_zero_of_one_le_re hu
      (h _ (he.trans hz) (zero_lt_one.trans_le hu))
  exact ⟨h _ hz hp, hp, lt_of_not_ge fun hle =>
    riemannZeta_ne_zero_of_one_le_re hle (h _ hz hp)⟩

theorem completed_diff {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hr : regular s ≠ 0) :
    DifferentiableAt ℂ (logDeriv completedRiemannZeta) s := by
  have hd : DifferentiableAt ℂ (logDeriv regular) s :=
    (regular_diff.analyticAt s).deriv.differentiableAt.div (regular_diff s) hr
  apply (hd.sub ((kernel_diff h0).add (kernel_diff h1))).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1,
    regular_diff.continuous.continuousAt.eventually_ne hr] with z hz ht hn
  simp [pole_split hz ht hn, kernel]

theorem zero_principal (z : ZeroTail.Zero) :
    principal (logDeriv completedRiemannZeta) z.val (order z) := by
  have h0 : z.val ≠ 0 := fun e => by simpa [e] using z.property.2.1
  have h1 : z.val ≠ 1 := fun e => by simpa [e] using z.property.2.2
  have he := JensenCount.same_order z.property.2.1 z.property.2.2
  have ht : analyticOrderAt regular z.val ≠ ⊤ := by rw [he]; exact zeta_analyticOrderAt_ne_top h1
  have ha := regular_diff.analyticAt z.val
  have h := log_principal ha ht
  simp only [analyticOrderNatAt, he] at h
  obtain ⟨G,hg,hh⟩ := h
  refine ⟨_, hg.sub ((kernel_diff h0).add (kernel_diff h1)), ?_⟩
  have hne := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr ht)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h0),
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h1), hne, hh] with s hs h1' hn' hd
  rw [pole_split hs h1' hn', hd, Pi.sub_apply, Pi.add_apply]
  simp only [order, analyticOrderNatAt, ofReal_natCast, kernel, sub_zero, one_div]
  ring

theorem pole_principal (p : ℂ) (hp : p = 0 ∨ p = 1) :
    principal (logDeriv completedRiemannZeta) p (-1) := by
  have hr : regular p ≠ 0 := by rcases hp with rfl | rfl <;> simp [regular]
  have hd : DifferentiableAt ℂ (logDeriv regular) p :=
    (regular_diff.analyticAt p).deriv.differentiableAt.div (regular_diff p) hr
  have hq : p ≠ 1-p := by rcases hp with rfl | rfl <;> norm_num
  refine ⟨_, hd.sub (kernel_diff hq), ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hq),
    eventually_nhdsWithin_of_eventually_nhds (regular_diff.continuous.continuousAt.eventually_ne hr),
    self_mem_nhdsWithin] with s hs hn h
  change s ≠ p at h
  rcases hp with rfl | rfl
  · simp only [sub_zero] at hs
    rw [pole_split h hs hn, Pi.sub_apply]
    simp [kernel]; ring
  · simp only [sub_self] at hs
    rw [pole_split hs h hn, Pi.sub_apply]
    simp [kernel]; ring

def Clear (R : ℝ) := ∀ z : ZeroTail.Zero, height z ≠ R

/-- The same residue calculation admits the constant test for counting. -/
theorem entire_formula {H : ℂ → ℂ} (ha : Differentiable ℂ H)
    {R : ℝ} (hr : 0 < R) (hR : Clear R) :
    boundary (fun t => logDeriv completedRiemannZeta t * H t) (-1/2) (3/2) R =
      2 * π * I * ((∑ z ∈ below R, (order z : ℂ) * H z.val) - (H 0 + H 1)) := by
  classical
  let U := (below R).image (fun z => z.val)
  let S := insert (0 : ℂ) (insert 1 U)
  let w := fun p : ℂ => (if p = 0 ∨ p = 1 then (-1 : ℂ)
    else (analyticOrderNatAt riemannZeta p : ℂ)) * H p
  have away (z : ZeroTail.Zero) : z.val ≠ 0 ∧ z.val ≠ 1 :=
    ⟨fun e => by simpa [e] using z.property.2.1, fun e => by simpa [e] using z.property.2.2⟩
  have mem (p : ℂ) : p ∈ S ↔ p = 0 ∨ p = 1 ∨ ∃ z ∈ below R, z.val = p := by
    simp only [S, U, Finset.mem_insert, Finset.mem_image]
  have hi : ∀ p ∈ S, inside R p := by
    intro p hp
    rcases (mem p).mp hp with rfl | rfl | ⟨z,hz,rfl⟩
    · norm_num [inside, hr]
    · norm_num [inside, hr]
    · exact ⟨by linarith [z.property.2.1], by linarith [z.property.2.2],
        lt_of_le_of_ne (mem_below.mp hz) (hR z)⟩
  have hpr : ∀ p ∈ S, principal (fun t => logDeriv completedRiemannZeta t * H t) p (w p) := by
    intro p hp
    apply principal_weight _ (ha.analyticAt p)
    by_cases h : p = 0 ∨ p = 1
    · rw [ite_eq_left h]; exact pole_principal p h
    rw [ite_eq_right h]
    rcases (mem p).mp hp with h0 | h1 | ⟨z,hz,rfl⟩
    · exact False.elim (h (Or.inl h0))
    · exact False.elim (h (Or.inr h1))
    · simpa only [order, ofReal_natCast] using zero_principal z
  have hd : ∀ z, box R z → (∀ p ∈ S, z ≠ p) → DifferentiableAt ℂ (fun t => logDeriv completedRiemannZeta t * H t) z := by
    intro z hz hn
    have h : regular z ≠ 0 := by
      intro h0
      let u : ZeroTail.Zero := ⟨z, regular_zero_strip h0⟩
      exact hn z ((mem z).mpr (Or.inr (Or.inr ⟨u, mem_below.mpr hz.2.2, rfl⟩))) rfl
    exact (completed_diff (hn 0 (by simp [S])) (hn 1 (by simp [S])) h).mul (ha z)
  have hv : ∑ p ∈ U, w p = ∑ z ∈ below R, (order z : ℂ) * H z.val := by
    unfold U
    rw [Finset.sum_image (g := fun z : ZeroTail.Zero => z.val) (fun _ _ _ _ e => Subtype.ext e)]
    apply Finset.sum_congr rfl
    intro z _
    simp [w, (away z).1, (away z).2, order]
  have hn : 0 ∉ U ∧ 1 ∉ U := by
    simp only [U, Finset.mem_image]
    constructor
    · rintro ⟨z,_,hz⟩; exact (away z).1 hz
    · rintro ⟨z,_,hz⟩; exact (away z).2 hz
  rw [residues hr S id Function.injective_id w hi hpr hd]
  unfold S
  rw [Finset.sum_insert (by simp [hn.1]), Finset.sum_insert hn.2, hv]
  simp only [w, true_or, or_true, ite_true]
  ring

theorem finite_formula {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    {R : ℝ} (hr : 0 < R) (hR : Clear R) : FiniteFormula g R := by
  have h0 : test g 0 = zeroPole g := by simp [test, zeroPole, div_eq_mul_inv]; ring_nf
  have h1 : test g 1 = onePole g := by
    rw [test, onePole, show ((1 : ℂ) - 1/2) / I = -I/2 by rw [div_eq_mul_inv, inv_I]; ring]
  have h := entire_formula (entire hg hc) hr hR
  rw [h0,h1] at h
  exact h

end
end Curvy.Contour
