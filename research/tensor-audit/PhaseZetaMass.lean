import PhaseSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ZetaMass

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Complex
open scoped Real

variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

/-- Multiplicity in Curvy's analytic-order convention, restricted to the line. -/
noncomputable def lineOrder (x : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta (1/2 + I*x)

theorem phaseZetaAtom (v : l.Phase m) (x : ℝ) :
    modeMeasure m.retainedᶜ m.law 1 {x} = ENNReal.ofReal (2 * π) * lineOrder x := by
  obtain ⟨n, ho, hm⟩ := (curvyPhaseSpectrum v).2.zeta_mass x
  have h : (1/2 + I*x : ℂ) ≠ 1 := by
    intro e
    have := congrArg re e
    norm_num at this
  rw [(analyticOn_riemannZeta _ h).meromorphicOrderAt_eq] at ho
  have hn : lineOrder x = n := by
    unfold lineOrder analyticOrderNatAt
    cases e : analyticOrderAt riemannZeta (1/2 + I*x) with
    | top => rw [e, ENat.map_top] at ho; simp at ho
    | coe k => rw [e, ENat.map_natCast] at ho; simpa using ho
  rw [hn, hm]

/-- The negative atomic term of the trivial wave on any finite set of
ordinates, including endpoints and zero. No completeness assumption. -/
theorem phaseZetaFinite (v : l.Phase m) (s : Finset ℝ) (w : ℝ → ℂ) :
    -(∑ x ∈ s, (((modeMeasure m.retainedᶜ m.law 1 {x}).toReal / (2 * π) : ℝ) : ℂ) * w x)
      = -(∑ x ∈ s, (lineOrder x : ℂ) * w x) := by
  refine congrArg Neg.neg (Finset.sum_congr rfl ?_)
  intro x _
  have h : (0 : ℝ) < 2 * π := by positivity
  rw [phaseZetaAtom v, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.le,
    mul_comm (2 * π), mul_div_cancel_right₀ _ h.ne']
  simp

#print axioms phaseZetaAtom
#print axioms phaseZetaFinite
end OAI.NumberTheory.Langlands.ArithmeticIntersections
