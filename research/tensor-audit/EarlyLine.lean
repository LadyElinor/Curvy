import EarlyBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ZetaMass

/- A separate scalar test. There is no support hypothesis on the finite set. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open _root_.MeasureTheory Complex
open scoped ENNReal Real
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

def curvyLineCost (F : TimeGroup G → ℂ) (s : Finset ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (4 * π)) * ∑ t ∈ s,
    ENNReal.ofReal (hsSq (sample F 1 t)) *
      (ENNReal.ofReal (2 * π) * analyticOrderNatAt riemannZeta (1/2 + I*t))

theorem curvyLine_le (hs : IsSpectrum S h) (F : TimeGroup G → ℂ) (s : Finset ℝ) :
    curvyLineCost F s ≤ spectralEnergy (modeMeasure S h) F := by
  let weight := fun (_ : UDual G) (t : ℝ) => ENNReal.ofReal (2 * π) *
    analyticOrderNatAt riemannZeta (1/2 + I*t)
  have bound : ∀ ρ ∈ ({1} : Finset (UDual G)), ∀ t ∈ s,
      weight ρ t ≤ (ρ.dim : ℝ≥0∞) * modeMeasure S h ρ {t} := by
    intro ρ hρ t _
    obtain rfl := Finset.mem_singleton.mp hρ
    obtain ⟨n, ho, hm⟩ := hs.zeta_mass t
    have hn : (1/2 + I*t : ℂ) ≠ 1 := by
      intro e
      have := congrArg re e
      norm_num at this
    rw [(analyticOn_riemannZeta _ hn).meromorphicOrderAt_eq] at ho
    have eq : analyticOrderNatAt riemannZeta (1/2 + I*t) = n := by
      unfold analyticOrderNatAt
      cases e : analyticOrderAt riemannZeta (1/2 + I*t) with
      | top => rw [e, ENat.map_top] at ho; simp at ho
      | coe k => rw [e, ENat.map_natCast] at ho; simpa using ho
    dsimp only [weight]
    rw [eq, UDual.dim_one, Nat.cast_one, one_mul, hm]
  simpa only [curvyBudget, Finset.sum_singleton, weight, curvyLineCost] using
    (curvyBudget_le weight F {1} (fun _ => s) bound)

#print axioms curvyLine_le
end OAI.NumberTheory.Langlands.ArithmeticIntersections
