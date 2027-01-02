import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/- A finite sample lower bound, conditional on the stated support inclusions.
   No choice of global truncation or implicit doubling of a half-axis. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Real Classical
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

def curvyFloor (ρ : UDual G) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if t = 0 ∧ HasRealType ρ then 4 * π else 2 * π)

theorem curvyMass (hs : IsSpectrum S h) (ρ : UDual G) (t : ℝ)
    (ht : t ∈ (modeMeasure S h ρ).support) :
    curvyFloor ρ t ≤ (ρ.dim : ℝ≥0∞) * modeMeasure S h ρ {t} := by
  unfold curvyFloor
  have lower : (if t = 0 ∧ HasRealType ρ then 4 * π else 2 * π) ≤
      ρ.dim * (modeMeasure S h ρ).real {t} := by
    split
    · next h0 => obtain ⟨rfl, hr⟩ := h0; exact hs.mass_zero ρ hr ht
    · exact hs.mass ρ t ht
  apply (ENNReal.ofReal_le_ofReal lower).trans
  rw [measureReal_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

def curvyBudget (weight : UDual G → ℝ → ℝ≥0∞) (F : TimeGroup G → ℂ) (D : Finset (UDual G))
    (T : UDual G → Finset ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (4 * π)) * ∑ ρ ∈ D, ∑ t ∈ T ρ,
    ENNReal.ofReal (hsSq (sample F ρ t)) * weight ρ t

theorem curvyBudget_le (weight : UDual G → ℝ → ℝ≥0∞) (F : TimeGroup G → ℂ)
    (D : Finset (UDual G)) (T : UDual G → Finset ℝ)
    (ht : ∀ ρ ∈ D, ∀ t ∈ T ρ, weight ρ t ≤ (ρ.dim : ℝ≥0∞) * modeMeasure S h ρ {t}) :
    curvyBudget weight F D T ≤ spectralEnergy (modeMeasure S h) F := by
  unfold curvyBudget spectralEnergy
  apply mul_le_mul_right
  refine le_trans ?_ (ENNReal.sum_le_tsum D)
  refine Finset.sum_le_sum fun ρ hρ => ?_
  let g := fun t => ENNReal.ofReal (hsSq (sample F ρ t))
  refine le_trans ?_ (mul_le_mul_right
    (setLIntegral_le_lintegral (μ := modeMeasure S h ρ) (T ρ) g) (ρ.dim : ℝ≥0∞))
  rw [lintegral_finset, Finset.mul_sum]
  refine Finset.sum_le_sum fun t hT => ?_
  rw [mul_left_comm (ρ.dim : ℝ≥0∞)]
  exact mul_le_mul_right (ht ρ hρ t hT) _

#print axioms curvyMass
#print axioms curvyBudget_le
end OAI.NumberTheory.Langlands.ArithmeticIntersections
