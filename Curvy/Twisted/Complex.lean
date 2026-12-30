module

public import Curvy.Frobenius.Sections
public import Curvy.Twisted.Character
public import Curvy.EntireLayers

/-! # The two exterior products determine a twisted quotient -/

@[expose] public section
namespace Curvy.Twisted
open Geometry Descent Frobenius Complex DirichletCharacter Set Filter Topology
noncomputable section

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (D : Levels)

/-- The quotient datum comes from the completed function. Nonvanishing at 2
rules out the identically zero symbol. -/
def layers (hχ : χ ≠ 1) : EntireLayers where
  u := ⟨completedLFunction χ, differentiable_completedLFunction hχ⟩
  base := 2
  nonzero := completedLFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)

/-- The differential is defined by the uncontinued local determinants. -/
abbrev d (χ : DirichletCharacter ℂ N) :=
  (cyclotomic χ).boundary D (gammaFactor χ) (reflectedFactor χ)

abbrev pairs (χ : DirichletCharacter ℂ N) :=
  (cyclotomic χ).pairs D (gammaFactor χ) (reflectedFactor χ)

variable (hχ : χ ≠ 1) (hp : χ.IsPrimitive)

include hp in
theorem graph (a b : E) :
    (a,b) ∈ pairs D χ ↔ b = (layers hχ).u * a := by
  rw [pairs, cyclotomic_pairs]
  constructor
  · intro h
    let g := (layers hχ).u * a
    have hf : AnalyticOnNhd ℂ b.val univ := fun z _ => (diff b).analyticAt z
    have hg : AnalyticOnNhd ℂ g.val univ := fun z _ => (diff g).analyticAt z
    have he : b.val =ᶠ[𝓝 (2 : ℂ)] g.val := by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
      change b.val s = completedLFunction χ s * a.val s
      rw [h.1 s hs, right_completed χ hs, mul_comm]
    exact Subtype.ext (hf.eq_of_eventuallyEq hg he)
  · rintro rfl
    constructor
    · intro s hs
      rw [right_completed χ hs, mul_comm]
      rfl
    · intro s hs
      rw [left_completed hp (by simp; linarith : 1 < (1-s).re), sub_sub_cancel, mul_comm]
      rfl

include hp in
theorem normalized :
    ((1 : E), (layers hχ).u) ∈ pairs D χ ∧ (layers hχ).u ≠ 0 := by
  refine ⟨(graph D hχ hp _ _).mpr (mul_one _).symm, fun e => (layers hχ).nonzero ?_⟩
  rw [e]
  rfl

include hχ hp in
theorem kernel : LinearMap.ker (d D χ) = ⊥ := by
  apply le_bot_iff.mp
  rintro ⟨⟨a,b⟩,ha⟩ he
  change b = 0 at he
  rw [Submodule.mem_bot]
  apply Subtype.ext
  refine Prod.ext ?_ he
  exact cancel_entire (layers hχ).nonzero
    (((graph D hχ hp _ _).mp ha).symm.trans (he.trans (mul_zero _).symm))

include hp in
theorem image : LinearMap.range (d D χ) = (layers hχ).ideal := by
  ext b
  rw [LinearMap.mem_range, EntireLayers.ideal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab⟩,rfl⟩
    exact ⟨a,(graph D hχ hp a b).mp hab⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,(graph D hχ hp a _).mpr rfl⟩,rfl⟩

abbrev H (χ : DirichletCharacter ℂ N) := E ⧸ (LinearMap.range (d D χ) : Ideal E)
def descend (χ : DirichletCharacter ℂ N) := Ideal.Quotient.mkₐ ℂ (LinearMap.range (d D χ))

def degreeOne (hχ : χ ≠ 1) (hp : χ.IsPrimitive) : H D χ ≃ₐ[ℂ] (layers hχ).Space :=
  Ideal.quotientEquivAlgOfEq ℂ (image D hχ hp)

/-- Local action of a cohomology class on the surviving powers of z − w. -/
def action (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (w : ℂ) (x : H D χ) :=
  (layers hχ).graded w (degreeOne D hχ hp x)

theorem trace (w : ℂ) (f : E) :
    (action D hχ hp w (descend D χ f)).trace =
      (analyticOrderNatAt (completedLFunction χ) w : ℂ) * f.val w :=
  (layers hχ).graded_trace w f

end
end Curvy.Twisted
