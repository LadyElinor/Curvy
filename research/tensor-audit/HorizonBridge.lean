module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

/-! A finite retained set cannot realize a nonzero translated horizon. -/
public noncomputable section
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open Filter Set MeasureTheory
open scoped Topology

namespace CurvyAudit
variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [MeasurableSpace G]
variable {m : PrimeMotion P G}

/-- For finite retained primes, a time test which vanishes strictly below
a bound eventually sees no horizon contribution at all. -/
theorem finite_horizon_eventually_zero (finite : m.retained.Finite)
    (f : TimeGroup G → ℝ) (c : ℝ)
    (support : ∀ (x : ℝ) (g : G), x < c → f (Multiplicative.ofAdd x, g) = 0) :
    ∀ᶠ y in atTop, horizonSum m.measure f y = 0 := by
  obtain ⟨B, hB⟩ := (finite.image logPrime).bddAbove
  filter_upwards [eventually_ge_atTop (B - c + 1)] with y hy
  unfold horizonSum
  calc
    _ = ∑' _ : Nat.Primes, (0 : ℝ) := by
      apply tsum_congr
      intro p
      by_cases hp : p ∈ m.retained
      · have hlog : logPrime p ≤ B := hB ⟨p, hp, rfl⟩
        have hlt : logPrime p - y < c := by linarith
        have hi : (fun g : G => f (Multiplicative.ofAdd (logPrime p - y), g)) =
            fun _ => 0 := funext (fun g => support _ g hlt)
        change deltaPrime p * (∫ g, f (Multiplicative.ofAdd (logPrime p - y), g) ∂m.measure p) = 0
        rw [hi, integral_zero, mul_zero]
      · simp [m.measure_of_notMem hp]
    _ = 0 := tsum_zero

variable [Group G] [TopologicalSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- An explicit compact continuous test with nonzero limiting integral
excludes a finite retained prime set from the actual horizon law. -/
theorem finite_horizon_obstruction (finite : m.retained.Finite)
    (f : TimeGroup G → ℝ) (c : ℝ) (continuous : Continuous f)
    (compact : HasCompactSupport f)
    (support : ∀ (x : ℝ) (g : G), x < c → f (Multiplicative.ofAdd x, g) = 0)
    (nonzero : ∫ z, f z ∂TimeGroup.kappa G ≠ 0) : ¬ m.Horizon := by
  intro h
  have hz : (fun y => horizonSum m.measure f y) =ᶠ[atTop] (fun _ => 0) :=
    finite_horizon_eventually_zero finite f c support
  have ht : Tendsto (horizonSum m.measure f) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' hz.symm
  exact nonzero (tendsto_nhds_unique (h f continuous compact) ht)

end CurvyAudit
