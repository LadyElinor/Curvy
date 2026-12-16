module

public import Curvy.ReturnClasses.MarkedDiagram
public import Curvy.RealGluing
public import Curvy.ExteriorTrace

/-! # Exterior equations and signed returns of the simultaneous blocks

The two specializations of the marked polynomial give the finite
factors in the two exterior equations. This works before any limit in
precision. At the center only the individual coefficients are evaluated.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Marked
open Companions Geometry Descent Complex Contour Polynomial RealStationary
open scoped ContDiff
noncomputable section

variable (q : Chain) (K : Caps) (x y z : ℕ)

/-- Reciprocal of the axis Y = 0 evaluated at p^(-s). -/
def forward (s : ℂ) (p : Nat.Primes) :=
  (((polynomialAt q K x y z p).eval 0).eval₂ (Int.castRingHom ℂ) ((p.val : ℂ)^(-s)))⁻¹

/-- Reciprocal of the axis X = 0 evaluated at p^(s-1). -/
def reverse (s : ℂ) (p : Nat.Primes) :=
  (((polynomialAt q K x y z p).map (evalRingHom 0)).eval₂
    (Int.castRingHom ℂ) ((p.val : ℂ)^(s-1)))⁻¹

theorem forward_eq (D : Levels) (s : ℂ) (p : Nat.Primes) :
    forward q K x y z s p = forwardFactor D s p := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  simp [forward, polynomialAt, PrimeBlock.x_axis, forwardFactor, det_pencil]

theorem reverse_eq (D : Levels) (s : ℂ) (p : Nat.Primes) :
    reverse q K x y z s p = reverseFactor D s p := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  simp [reverse, polynomialAt, PrimeBlock.y_axis, reverseFactor, det_dual]

theorem right_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (forward q K x y z s) (riemannZeta s) := by
  rw [funext (forward_eq q K x y z 0 s)]
  exact forward_product _ hs

theorem left_product {s : ℂ} (hs : s.re < 0) :
    HasProd (reverse q K x y z s) (riemannZeta (1-s)) := by
  rw [funext (reverse_eq q K x y z 0 s)]
  exact reverse_product _ hs

/-- Keep the real profile separate from the four finite incidences. -/
def Glue (f : ℝ → ℝ) (a b : E) : Prop :=
  (∀ s : ℂ, 1 < s.re → b.val s = a.val s * (factor f s * ∏' p, forward q K x y z s p)) ∧
  (∀ s : ℂ, s.re < 0 → b.val s = a.val s * (factor f (1-s) * ∏' p, reverse q K x y z s p))

theorem glue_iff (D : Levels) (f : ℝ → ℝ) (a b : E) :
    Glue q K x y z f a b ↔ Section D f a b := by
  simp only [Glue, Section, forward_eq q K x y z D, reverse_eq q K x y z D]

theorem select {f : ℝ → ℝ} (hd : Differentiable ℝ f) (h0 : f 0 = 1) (hr : Rotates f) :
    (∃ a b : E, b ≠ 0 ∧ Glue q K x y z f a b) ↔ f = standard := by
  simp only [glue_iff q K x y z 0]
  exact glues_iff 0 hd h0 hr

theorem section_iff (D : Levels) (a b : E) :
    Glue q K x y z standard a b ↔ (a,b) ∈ sections D := by
  rw [glue_iff q K x y z D, Section, selected standard_stationary]
  rfl

def domain : Submodule E (E × E) where
  carrier := {v | Glue q K x y z standard v.1 v.2}
  zero_mem' := (section_iff q K x y z 0 0 0).mpr (sections 0).zero_mem
  add_mem' { _u _v } hu hv := (section_iff q K x y z 0 _ _).mpr
    ((sections 0).add_mem ((section_iff q K x y z 0 _ _).mp hu)
      ((section_iff q K x y z 0 _ _).mp hv))
  smul_mem' c _v hv := (section_iff q K x y z 0 _ _).mpr
    ((sections 0).smul_mem c ((section_iff q K x y z 0 _ _).mp hv))

theorem domain_eq (D : Levels) : domain q K x y z = sections D := by
  ext v
  exact section_iff q K x y z D v.1 v.2

def differential : ↥(domain q K x y z) →ₗ[E] E :=
  (LinearMap.snd E E E).comp (domain q K x y z).subtype

theorem kernel : LinearMap.ker (differential q K x y z) = ⊥ := by
  unfold differential
  rw [domain_eq q K x y z 0]
  exact Descent.degree_zero 0

theorem image : LinearMap.range (differential q K x y z) = ideal := by
  unfold differential
  rw [domain_eq q K x y z 0]
  exact image_eq 0

def quotient : (E ⧸ LinearMap.range (differential q K x y z)) ≃ₐ[ℂ] Space :=
  Ideal.quotientEquivAlgOfEq ℂ (image q K x y z)

/-- Both directions use traces of powers of the actual marked blocks. -/
def signed (g : ℝ → ℝ) (r : Packet) : ℂ :=
  let _ : NeZero r.1.val := ⟨r.1.property.ne_zero⟩
  let A := PrimeBlock.block r.1.val (depth q K r.1) (first q x y)
  let B := PrimeBlock.block r.1.val (depth q K r.1) (second q y z)
  (-log (r.1.val : ℂ)) * ((r.1.val : ℂ)^(-(1/2 : ℂ)))^(r.2+1) *
    (((A^(r.2+1)).trace : ℂ) * g (time r) + ((B^(r.2+1)).transpose.trace : ℂ) * g (-time r))

theorem signed_eq (D : Levels) (g : ℝ → ℝ) :
    signed q K x y z g = signedCoefficient D g := by
  funext r
  let _ : NeZero r.1.val := ⟨r.1.property.ne_zero⟩
  simp only [signed,signedCoefficient,Matrix.trace_transpose,PrimeBlock.power_trace,
    reverse_value,forward_value,show 1-(1/2 : ℂ) = 1/2 by norm_num,Int.cast_one]
  ring

theorem trace (D : Levels) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Summable (signed q K x y z g) ∧
    HasSum (contribution D (liftTest g))
      ((∑' r, signed q K x y z g r) + phaseTerm (liftTest g) +
        (boundaryMatrix D (multiplier (lift_smooth hg).continuous (lift_compact hc))).trace) := by
  rw [signed_eq q K x y z D]
  exact determinant_trace D hg hc

/-- A blank finite-place window, allowing different values at opposite times. -/
theorem at_six {g : ℝ → ℝ}
    (h : Set.Ioi 0 ∩ Function.support (SpectralTests.symmetrize g) ⊆
      Set.Ioo (Real.log 5) (Real.log 7)) : HasSum (signed q K x y z g) 0 := by
  have hp : HasSum (SpectralTests.packetTerm g) 0 := by
    rw [SpectralTests.reindex, SpectralTests.signed_eq]
    exact hasSum_primeTest_six h
  have he : signed q K x y z g = fun r => (SpectralTests.packetTerm g r : ℂ) := by
    rw [signed_eq q K x y z 0]
    funext r
    rw [← return_eq (fun _ => 0)]
    exact centered_returns 0 r.1 g r.2
  rw [he]
  simpa only [map_zero, Function.comp_def, ofRealCLM_apply] using hp.map ofRealCLM ofRealCLM.continuous

open Filter Topology in
/-- Convergence in both exterior domains, simultaneously with exact
stabilization of every mixed readout. The two spectral arguments need
not be reflections of one another. -/
theorem simultaneous {I : Type} {l : Filter I} {k : I → Caps} {S : I → Finset Nat.Primes}
    (hk : Tendsto k l atTop) (hS : Tendsto S l atTop) {s t : ℂ}
    (hs : 1 < s.re) (ht : t.re < 0) :
    Tendsto (fun i => ∏ p ∈ S i, forward q (k i) x y z s p) l (𝓝 (riemannZeta s)) ∧
    Tendsto (fun i => ∏ p ∈ S i, reverse q (k i) x y z t p) l (𝓝 (riemannZeta (1-t))) ∧
    ∀ᶠ i in l, ∀ u v w, (∏ p ∈ S i, coefficient q (k i) u v w p) = joint q u v w := by
  refine ⟨?_,?_,exhaustion q hk hS⟩
  · simp_rw [fun i => forward_eq q (k i) x y z 0]
    exact (forward_product 0 hs).comp hS
  · simp_rw [fun i => reverse_eq q (k i) x y z 0]
    exact (reverse_product 0 ht).comp hS

end
end Curvy.ReturnClasses.Marked
