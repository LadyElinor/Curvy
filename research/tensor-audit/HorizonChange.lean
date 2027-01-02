import OAI.NumberTheory.Langlands.ArithmeticIntersections.Horizon

/-! A translated limit ignores changes at finitely many primes.
This property concerns the limit alone. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Filter Set
open scoped Topology

variable {G : Type} [MeasurableSpace G] [TopologicalSpace G]
    {ν μ : Nat.Primes → Measure G} {S : Set Nat.Primes}

theorem curvyHorizonTail (hs : S.Finite) (h : ∀ p ∉ S, ν p = μ p)
    {f : TimeGroup G → ℝ} (hf : HasCompactSupport f) :
    horizonSum ν f =ᶠ[atTop] horizonSum μ f := by
  obtain ⟨a, ha⟩ := (hf.isCompact.image
    (show Continuous (fun z : TimeGroup G => z.1.toAdd) from
      continuous_toAdd.comp continuous_fst)).bddBelow
  obtain ⟨b, hb⟩ := (hs.image logPrime).bddAbove
  filter_upwards [eventually_gt_atTop (b-a)] with y hy
  unfold horizonSum
  apply tsum_congr
  intro p
  by_cases hp : p ∈ S
  · have upper : logPrime p ≤ b := hb ⟨p, hp, rfl⟩
    have zero : (fun g : G => f (Multiplicative.ofAdd (logPrime p - y), g)) =
        fun _ => 0 := by
      funext g
      by_contra hn
      have low : a ≤ logPrime p - y :=
        ha ⟨(Multiplicative.ofAdd (logPrime p - y), g), subset_closure hn, rfl⟩
      linarith
    rw [zero, integral_zero, integral_zero]
  · rw [h p hp]

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem curvyHorizonChange (hs : S.Finite) (h : ∀ p ∉ S, ν p = μ p) :
    HorizonLaw ν ↔ HorizonLaw μ := by
  constructor
  · exact fun hv f hc hf => (hv f hc hf).congr' (curvyHorizonTail hs h hf)
  · exact fun hm f hc hf => (hm f hc hf).congr' (curvyHorizonTail hs h hf).symm

#print axioms curvyHorizonTail
#print axioms curvyHorizonChange
end OAI.NumberTheory.Langlands.ArithmeticIntersections
