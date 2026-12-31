module

public import Curvy.Cubic.Cohomology
public import Curvy.EntireLayers
public import Curvy.FiniteContour
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-! # Completed cubic exterior complex

The arithmetic inputs are the two actual Frobenius circles, including the
inertia-fixed line. Entire continuation and the functional equation are
explicit hypotheses, not conclusions of this construction.
-/

@[expose] public section
namespace Curvy.CubicField
open Geometry Descent Frobenius Complex Set Filter Topology
noncomputable section

private theorem dual_euler {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (S : Circle G ι) (h : ∀ g : G, IsConj g g⁻¹) (p : Nat.Primes) (X : ℂ) :
    S.dual.euler p X = S.euler p X := by
  cases he : S.frob p with
  | none =>
    rw [S.omitted_euler p he, S.dual.omitted_euler p (show S.dual.frob p = none from he)]
  | some g =>
    obtain ⟨b,hb⟩ := isConj_iff.mp (h g)
    let a : Nat.Primes → G := fun _ => b
    rw [← S.conjugate_euler p a X]
    simp only [Circle.euler, Circle.localMatrix, Circle.dual, Circle.conjugate, he,
      Option.map_some, Option.elim_some, a, hb, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← Matrix.transpose_smul, ← Matrix.transpose_one (α := ℂ), ← Matrix.transpose_sub,
      Matrix.det_transpose, Matrix.transpose_one]

theorem main_dual_euler (p : Nat.Primes) (X : ℂ) :
    main.dual.euler p X = main.euler p X :=
  dual_euler main (fun g => Equiv.Perm.isConj_iff_cycleType_eq.mpr
    (Equiv.Perm.cycleType_inv g).symm) p X

theorem line_dual_euler (p : Nat.Primes) (X : ℂ) :
    line.dual.euler p X = line.euler p X :=
  dual_euler line (fun g => by cases g; exact IsConj.refl _) p X

theorem right_independent (D D' : Levels) (s : ℂ) : right D s = right D' s := by
  simp only [right, Circle.rightFactor, Circle.det_right]

theorem left_reflected (D : Levels) (s : ℂ) : left D s = right D (1-s) := by
  simp only [left, right, Circle.left_reflection, Circle.rightFactor, Circle.det_right,
    main_dual_euler, line_dual_euler]

theorem left_independent (D D' : Levels) (s : ℂ) : left D s = left D' s := by
  rw [left_reflected, left_reflected, right_independent D D']

private theorem local_ne {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
    (S : Circle G ι) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    S.euler p ((p.val : ℂ)^(-s)) ≠ 0 := by
  have h := congrArg Matrix.det (S.resolvent_summable p hs).one_sub_mul_tsum_pow
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Finite arithmetic truncations cannot have a zero in the positive half-plane. -/
theorem finite_determinant_ne_zero (P : Finset Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ P, euler p ((p.val : ℂ)^(-s))) ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun p _ => mul_ne_zero (local_ne main p hs) (local_ne line p hs)

def heckeArch (s : ℂ) : ℂ := (229 : ℂ) ^ (s / 2) * Gammaℝ s ^ 2

theorem heckeArch_ne_zero {s : ℂ} (hs : 0 < s.re) : heckeArch s ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))

/-- Analytic bridge, deliberately not an axiom or a construction of the Hecke function.
The entire symbol agrees with the actual product and is self-reflected. -/
structure HeckeCompletion where
  u : E
  agrees : ∀ s : ℂ, 1 < s.re → u.val s = heckeArch s * right (fun _ => 0) s
  reflected : ∀ s : ℂ, u.val (1-s) = u.val s

namespace HeckeCompletion

variable (C : HeckeCompletion) (D : Levels)

theorem right_agrees {s : ℂ} (hs : 1 < s.re) :
    C.u.val s = heckeArch s * right D s := by
  rw [C.agrees s hs, right_independent _ D]

theorem left_agrees {s : ℂ} (hs : s.re < 0) :
    C.u.val s = heckeArch (1-s) * left D s := by
  rw [left_reflected, ← C.right_agrees D (by simp; linarith), C.reflected]

theorem right_nonzero {s : ℂ} (hs : 1 < s.re) : C.u.val s ≠ 0 :=
  by rw [C.agrees s hs]; exact mul_ne_zero (heckeArch_ne_zero (by linarith)) (right_trace (fun _ => 0) hs).1

theorem strip {z : ℂ} (h : C.u.val z = 0) : 0 ≤ z.re ∧ z.re ≤ 1 := by
  constructor
  · by_contra! hl
    have hn := C.right_nonzero (s := 1-z) (by simp; linarith)
    exact hn ((C.reflected z).trans h)
  · by_contra! hr
    exact C.right_nonzero hr h

def layers : EntireLayers where
  u := C.u
  base := 2
  nonzero := C.right_nonzero (by norm_num)

end HeckeCompletion

/-- Degree zero is specified solely by the two exterior half-plane products,
without using the completed symbol or its zeros. -/
def heckePairs (D : Levels) : Submodule E (E × E) where
  carrier := {x | (∀ s : ℂ, 1 < s.re → x.2.val s = x.1.val s * (heckeArch s * right D s)) ∧
    (∀ s : ℂ, s.re < 0 → x.2.val s = x.1.val s * (heckeArch (1-s) * left D s))}
  zero_mem' := by constructor <;> intro s _ <;> exact (zero_mul _).symm
  add_mem' := by
    intro x y hx hy
    constructor
    · intro s hs
      change x.2.val s + y.2.val s = (x.1.val s + y.1.val s) * _
      rw [add_mul, hx.1 s hs, hy.1 s hs]
    · intro s hs
      change x.2.val s + y.2.val s = (x.1.val s + y.1.val s) * _
      rw [add_mul, hx.2 s hs, hy.2 s hs]
  smul_mem' := by
    intro c x hx
    constructor
    · intro s hs
      change c.val s * x.2.val s = (c.val s * x.1.val s) * _
      rw [hx.1 s hs, mul_assoc]
    · intro s hs
      change c.val s * x.2.val s = (c.val s * x.1.val s) * _
      rw [hx.2 s hs, mul_assoc]

def heckeD (D : Levels) : ↥(heckePairs D) →ₗ[E] E :=
  (LinearMap.snd E E E).comp (heckePairs D).subtype

theorem heckePairs_independent (D D' : Levels) : heckePairs D = heckePairs D' := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [right_independent D D', left_independent D D']

/-- A normalized entire pair, if constructed from the exterior arithmetic,
would itself supply the analytic bridge. This does not establish existence. -/
def completionOfPair (D : Levels) (b : E) (hb : ((1 : E),b) ∈ heckePairs D) :
    HeckeCompletion where
  u := b
  agrees := by
    intro s hs
    have h := hb.1 s hs
    change b.val s = 1 * (heckeArch s * right D s) at h
    rw [one_mul, right_independent D (fun _ => 0)] at h
    exact h
  reflected := by
    have hf : AnalyticOnNhd ℂ (mirror b).val univ := fun z _ => (diff (mirror b)).analyticAt z
    have hg : AnalyticOnNhd ℂ b.val univ := fun z _ => (diff b).analyticAt z
    have he : (mirror b).val =ᶠ[𝓝 (2 : ℂ)] b.val := by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
      have hl := hb.2 (1-s) (by simp; linarith)
      have hr := hb.1 s hs
      change b.val (1-s) = 1 * (heckeArch (1-(1-s)) * left D (1-s)) at hl
      change b.val s = 1 * (heckeArch s * right D s) at hr
      rw [one_mul, sub_sub_cancel, left_reflected, sub_sub_cancel] at hl
      rw [one_mul] at hr
      exact hl.trans hr.symm
    intro s
    exact congrFun (hf.eq_of_eventuallyEq hg he) s

theorem heckeRange_independent (D D' : Levels) :
    LinearMap.range (heckeD D) = LinearMap.range (heckeD D') := by
  ext b
  simp only [LinearMap.mem_range]
  constructor <;> rintro ⟨⟨x,hx⟩,rfl⟩
  · exact ⟨⟨x,heckePairs_independent D D' ▸ hx⟩,rfl⟩
  · exact ⟨⟨x,heckePairs_independent D' D ▸ hx⟩,rfl⟩

namespace HeckeCompletion
variable (C : HeckeCompletion) (D : Levels)

theorem graph (a b : E) : (a,b) ∈ heckePairs D ↔ b = C.u * a := by
  constructor
  · intro h
    let g := C.u * a
    have hf : AnalyticOnNhd ℂ b.val univ := fun z _ => (diff b).analyticAt z
    have hg : AnalyticOnNhd ℂ g.val univ := fun z _ => (diff g).analyticAt z
    have he : b.val =ᶠ[𝓝 (2 : ℂ)] g.val := by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
      change b.val s = C.u.val s * a.val s
      exact (h.1 s hs).trans (by rw [C.right_agrees D hs, mul_comm])
    exact Subtype.ext (hf.eq_of_eventuallyEq hg he)
  · rintro rfl
    constructor
    · intro s hs
      change C.u.val s * a.val s = _
      rw [C.right_agrees D hs, mul_comm]
    · intro s hs
      change C.u.val s * a.val s = _
      rw [C.left_agrees D hs, mul_comm]

theorem normalized : ((1 : E), C.u) ∈ heckePairs D ∧ C.u ≠ 0 := by
  refine ⟨(C.graph D _ _).mpr (mul_one _).symm, fun e => C.layers.nonzero ?_⟩
  change C.u.val 2 = 0
  rw [e]
  rfl

include C in
theorem kernel : LinearMap.ker (heckeD D) = ⊥ := by
  apply le_bot_iff.mp
  rintro ⟨⟨a,b⟩,ha⟩ he
  change b = 0 at he
  rw [Submodule.mem_bot]
  apply Subtype.ext
  refine Prod.ext ?_ he
  exact cancel_entire C.layers.nonzero
    (((C.graph D _ _).mp ha).symm.trans (he.trans (mul_zero _).symm))

theorem image : LinearMap.range (heckeD D) = C.layers.ideal := by
  ext b
  rw [LinearMap.mem_range, EntireLayers.ideal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab⟩,rfl⟩
    exact ⟨a,(C.graph D a b).mp hab⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,(C.graph D a _).mpr rfl⟩,rfl⟩

end HeckeCompletion

abbrev HeckeH (D : Levels) := E ⧸ (LinearMap.range (heckeD D) : Ideal E)
def heckeDescend (D : Levels) := Ideal.Quotient.mkₐ ℂ (LinearMap.range (heckeD D))

namespace HeckeCompletion
variable (C : HeckeCompletion) (D : Levels)

def degreeOne : HeckeH D ≃ₐ[ℂ] C.layers.Space :=
  Ideal.quotientEquivAlgOfEq ℂ (C.image D)

def action (w : ℂ) (x : HeckeH D) := C.layers.graded w (C.degreeOne D x)

theorem trace (w : ℂ) (f : E) :
    (C.action D w (heckeDescend D f)).trace =
      (analyticOrderNatAt C.u.val w : ℂ) * f.val w :=
  C.layers.graded_trace w f


end HeckeCompletion

private theorem gamma_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := differentiable_Gammaℝ_inv.differentiableAt (x := s)
  have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by ext z; simp
  rw [← he]
  exact h.inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))

private theorem conductor_deriv (s : ℂ) :
    HasDerivAt (fun z : ℂ => (229 : ℂ) ^ (z / 2))
      ((229 : ℂ) ^ (s / 2) * log 229 * (1 / 2)) s :=
  ((hasDerivAt_id' s).div_const 2).const_cpow (Or.inl (by norm_num))

theorem heckeArch_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ heckeArch s :=
  (conductor_deriv s).differentiableAt.mul ((gamma_diff hs).pow 2)

theorem heckeArch_log {s : ℂ} (hs : 0 < s.re) :
    logDeriv heckeArch s = log 229 / 2 + 2 * logDeriv Gammaℝ s := by
  have hc : (229 : ℂ) ^ (s/2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hd := conductor_deriv s
  unfold heckeArch
  rw [logDeriv_fun_mul (f := fun z : ℂ => (229 : ℂ) ^ (z / 2))
    (g := fun z : ℂ => Gammaℝ z ^ 2) s hc (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))
    hd.differentiableAt ((gamma_diff hs).pow 2), logDeriv_fun_pow (gamma_diff hs) 2]
  rw [logDeriv_apply (fun z : ℂ => (229 : ℂ) ^ (z / 2)), hd.deriv]
  push_cast
  field_simp

def heckeRightSignal (D : Levels) (s : ℂ) :=
  log 229 / 2 + 2 * logDeriv Gammaℝ s +
    ∑' r : Nat.Primes × ℕ, cohomologyTrace r.1 r.2 * forwardReturn D r.1 s r.2

def heckeLeftSignal (D : Levels) (s : ℂ) :=
  -(log 229 / 2 + 2 * logDeriv Gammaℝ (1-s)) +
    ∑' r, (main.leftReturn D s r + line.leftReturn D s r)

namespace HeckeCompletion
variable (C : HeckeCompletion) (D : Levels)

theorem right_signal {s : ℂ} (hs : 1 < s.re) :
    logDeriv C.u.val s = heckeRightSignal D s := by
  have he : C.u.val =ᶠ[𝓝 s] fun z => heckeArch z * right D z := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact C.right_agrees D hz
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_fun_mul s (heckeArch_ne_zero (by linarith)) (right_trace D hs).1
      (heckeArch_diff (by linarith))
      ((main.right_global D hs).1.mul (line.right_global D hs).1),
    heckeArch_log (by linarith), heckeRightSignal, (cohomology_sum D hs).tsum_eq]

theorem left_signal {s : ℂ} (hs : s.re < 0) :
    logDeriv C.u.val s = heckeLeftSignal D s := by
  have ht : 1 < (1-s).re := by simp; linarith
  have hp : 0 < (1-s).re := by linarith
  have he : C.u.val =ᶠ[𝓝 s] fun z => heckeArch (1-z) * left D z := by
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact C.left_agrees D hz
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  have hlog := logDeriv_comp (f := heckeArch) (heckeArch_diff hp) hd.differentiableAt
  rw [hd.deriv, heckeArch_log hp] at hlog
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_fun_mul (f := fun z : ℂ => heckeArch (1-z)) (g := left D) s
      (heckeArch_ne_zero hp) (left_trace D hs).1
      ((heckeArch_diff hp).comp s hd.differentiableAt)
      ((main.left_global D hs).1.mul (line.left_global D hs).1),
    show (fun z => heckeArch (1-z)) = heckeArch ∘ (fun z => 1-z) from rfl,
    hlog, heckeLeftSignal, (left_trace D hs).2.tsum_eq]
  ring


open Contour
open scoped Real

def clear (R : ℝ) : Prop := ∀ z, C.u.val z = 0 → |z.im| ≠ R

theorem finite (R : ℝ) :
    {z | C.u.val z = 0 ∧ |z.im| ≤ R ∧ 0 ≤ z.re ∧ z.re ≤ 1}.Finite := by
  have ha : AnalyticOnNhd ℂ C.u.val univ := fun z _ => (diff C.u).analyticAt z
  have hd : {z | C.u.val z = 0}ᶜ ∈ codiscrete ℂ :=
    ha.preimage_zero_mem_codiscreteWithin (x := 2) C.layers.nonzero (mem_univ _)
      isConnected_univ
  have hk : IsCompact (reProdIm (Icc (0 : ℝ) 1) (Icc (-R) R)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : IsClosed {z | C.u.val z = 0} :=
    isClosed_eq (diff C.u).continuous continuous_const
  have hi : IsDiscrete {z | C.u.val z = 0} := by
    simpa using (mem_codiscrete'.mp hd).2
  refine ((hk.inter_right hc).finite (hi.mono inter_subset_right)).subset ?_
  rintro z ⟨hz,ht,hl,hu⟩
  exact ⟨mem_reProdIm.mpr ⟨⟨hl,hu⟩,abs_le.mp ht⟩,hz⟩

def points (R : ℝ) := (C.finite R).toFinset

theorem mem_points {R : ℝ} {z : ℂ} :
    z ∈ C.points R ↔ C.u.val z = 0 ∧ |z.im| ≤ R := by
  rw [points, Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,C.strip h.1⟩⟩

/-- Clear heights exist in every nonempty interval, with no zero-count estimate. -/
theorem clear_between {a b : ℝ} (hab : a < b) : ∃ R ∈ Ioo a b, C.clear R := by
  obtain ⟨R,hR,hout⟩ := (Ioo_infinite hab).exists_notMem_finite
    ((C.points b).finite_toSet.image (fun z => |z.im|))
  refine ⟨R,hR,fun z hz he => hout ⟨z,?_,he⟩⟩
  exact C.mem_points.mpr ⟨hz,he.le.trans hR.2.le⟩

def window (R : ℝ) (x : HeckeH D) :=
  ∑ z ∈ C.points R, (C.action D z x).trace

theorem finite_trace {R : ℝ} (hr : 0 < R) (hc : C.clear R) (f : E) :
    Contour.boundary (fun z => logDeriv C.u.val z * f.val z) (-1/2) (3/2) R =
      2 * π * I * C.window D R (heckeDescend D f) := by
  have ha : AnalyticOnNhd ℂ C.u.val univ := fun z _ => (diff C.u).analyticAt z
  refine residues hr (C.points R) id Function.injective_id
    (fun z => (C.action D z (heckeDescend D f)).trace) ?_ ?_ ?_
  · intro z hz
    obtain ⟨he,ht⟩ := C.mem_points.mp hz
    obtain ⟨hl,hu⟩ := C.strip he
    exact ⟨by simp; linarith, by simp; linarith, ht.lt_of_ne (hc z he)⟩
  · intro z _
    rw [C.trace]
    apply principal_weight _ ((diff f).analyticAt z)
    apply log_principal (ha z (mem_univ z))
    apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (x := 2) (mem_univ _) (mem_univ _)
    rw [analyticOrderAt_eq_zero.mpr (.inr (show C.u.val 2 ≠ 0 from C.layers.nonzero))]
    simp
  · intro z hz hn
    have he : C.u.val z ≠ 0 :=
      fun e => hn z (C.mem_points.mpr ⟨e,hz.2.2⟩) rfl
    have ht := ha z (mem_univ z)
    exact (ht.deriv.differentiableAt.div ht.differentiableAt he).mul (diff f z)

theorem window_independent (D' : Levels) (R : ℝ) (f : E) :
    C.window D R (heckeDescend D f) = C.window D' R (heckeDescend D' f) := by
  unfold window
  simp_rw [C.trace]

def rectangle (R : ℝ) (f : E) :=
  let g := fun z => logDeriv C.u.val z * f.val z
  across g (-1/2) (3/2) (-R) - across g (-1/2) (3/2) R +
    I * segment (fun z => heckeRightSignal D z * f.val z) (3/2) R -
    I * segment (fun z => heckeLeftSignal D z * f.val z) (-1/2) R

theorem packet_trace {R : ℝ} (hr : 0 < R) (hc : C.clear R) (f : E) :
    C.rectangle D R f = 2 * π * I * C.window D R (heckeDescend D f) := by
  let g := fun z => logDeriv C.u.val z * f.val z
  have hR : segment g (3/2) R =
      segment (fun z => heckeRightSignal D z * f.val z) (3/2) R := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g]
    rw [C.right_signal D (s := Contour.line (3/2) t) (by rw [line_re]; norm_num)]
  have hL : segment g (-1/2) R =
      segment (fun z => heckeLeftSignal D z * f.val z) (-1/2) R := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g]
    rw [C.left_signal D (s := Contour.line (-1/2) t) (by rw [line_re]; norm_num)]
  rw [← C.finite_trace D hr hc, Contour.boundary]
  unfold rectangle
  rw [← hR, ← hL]

theorem vanishes_on_boundary {R : ℝ} (hr : 0 < R) (hc : C.clear R) (x : heckePairs D) :
    C.rectangle D R (heckeD D x) = 0 := by
  have hz : heckeDescend D (heckeD D x) = heckeDescend D 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (LinearMap.mem_range_self _ x)
  rw [C.packet_trace D hr hc, hz, window]
  simp_rw [C.trace]
  simp

end HeckeCompletion
end
end Curvy.CubicField
