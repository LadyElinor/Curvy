module
public import OAI.NumberTheory.Langlands.Explicit.Recurrence
import OAI.NumberTheory.Langlands.Explicit.PrimeBump
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A conditional application of the actual upstream recurrence theorem.
    No dependency from the Curvy Lake library. -/

public section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Explicit
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace CurvyAudit

/-- Comparison on strictly positive compact supports is sufficient, given
the upstream spectral expansion and analytic continuation law. -/
theorem positiveAgreement {D : ExplicitData} {E : (ℝ → ℂ) → ℂ}
    (hs : IsSpectral E) (ha : D.IsAnalytic)
    (positive : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi 0 → D.trace f = E f) :
    ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → D.trace f = E f := by
  let h : HasDiscrepancy (fun f ↦ D.trace f - E f) (0 : ℝ → ℂ) := by
    constructor
    · intro K _ _
      have hz : K.indicator (0 : ℝ → ℂ) = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ K <;> simp [Set.indicator, hx]
      rw [hz]
      exact summable_zero
    · intro r _
      exact ⟨0, by simp⟩
    · intro y _ L hL x h hs _ hc
      have he : ∀ᶠ n in atTop, L (h n) = 0 := by
        filter_upwards [hc 1 zero_lt_one] with n hn
        have compact : HasCompactSupport (h n) :=
          (isCompact_closedBall x 1).of_isClosed_subset
            isClosed_closure (hn.trans Metric.ball_subset_closedBall)
        have hl := hL (h n) (hs n) compact
        exact (show (0 : ℂ) = L (h n) by simpa using hl).symm
      exact tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm)
    · refine ⟨0, by simp, by simp, ?_⟩
      intro f hf hc hp
      simp [positive f hf hc hp]
  exact (Explicit.recurrence.eq hs ha h).1

/-- A nonzero point correction cannot meet both the analytic and spectral
hypotheses if it otherwise agrees on all smooth compactly supported tests. -/
theorem noPointShift {D : ExplicitData} {E : (ℝ → ℂ) → ℂ} {c : ℂ}
    (hs : IsSpectral E) (ha : D.IsAnalytic)
    (shift : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      D.trace f - E f = c * f 0) :
    c = 0 := by
  have he := positiveAgreement hs ha (fun f hf hc hp => by
    have h0 : f 0 = 0 := by
      by_contra hn
      have hz : (0 : ℝ) ∈ Function.support f := hn
      exact (lt_irrefl (0 : ℝ)) (hp (subset_tsupport f hz))
    exact sub_eq_zero.mp (by simpa [h0] using shift f hf hc))
  obtain ⟨f, hf, hc, _, h1, _⟩ := exists_bump
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
  simpa [he f hf hc, h1] using (shift f hf hc).symm

theorem notSpectralOfShift {D : ExplicitData} {E : (ℝ → ℂ) → ℂ} {c : ℂ}
    (ha : D.IsAnalytic) (hc : c ≠ 0)
    (shift : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      D.trace f - E f = c * f 0) :
    ¬ IsSpectral E := fun hs => hc (noPointShift hs ha shift)

end CurvyAudit
