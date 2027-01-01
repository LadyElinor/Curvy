module
public import RecurrenceBridge
import OAI.NumberTheory.Langlands.Explicit.PrimeBump

/-! An adversarial candidate whose origin defect is invisible to every
strictly positive support test. It satisfies no spectral assumption. -/

public section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Explicit
open Set
open scoped ContDiff Topology

namespace CurvyAudit

@[expose] noncomputable def shifted (D : ExplicitData) (c : ℂ) (f : ℝ → ℂ) :=
  D.trace f - c * f 0

theorem shiftedPositive (D : ExplicitData) (c : ℂ) (f : ℝ → ℂ)
    (hp : tsupport f ⊆ Ioi 0) : D.trace f = shifted D c f := by
  have h0 : f 0 = 0 := by
    by_contra hn
    exact (lt_irrefl (0 : ℝ)) (hp (subset_tsupport f hn))
  simp [shifted, h0]

theorem shiftedCounterexample (D : ExplicitData) {c : ℂ} (hc : c ≠ 0) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 1 ∧
      D.trace f ≠ shifted D c f := by
  obtain ⟨f, hf, hfc, _, h1, _⟩ := exists_bump
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
  refine ⟨f, hf, hfc, h1, ?_⟩
  intro he
  have h : D.trace f - shifted D c f = 0 := sub_eq_zero.mpr he
  exact hc (by simpa [shifted, h1] using h)

theorem shiftedNotSpectral {D : ExplicitData} (ha : D.IsAnalytic) {c : ℂ} (hc : c ≠ 0) :
    ¬ IsSpectral (shifted D c) := by
  apply notSpectralOfShift ha hc
  intro f _ _
  simp [shifted]

end CurvyAudit
