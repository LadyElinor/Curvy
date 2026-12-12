module

public import Curvy.OddCohomology
public import Curvy.FrobeniusWitness
public import Mathlib.LinearAlgebra.Trace

/-! # Detecting cohomology from arithmetic witnesses

The geometric input to the first theorem is the presence of fixed points
in every neighborhood for the stated orders. The prime sequence, injection
into the quotient, finite trace and scalar contraction are algebraic.
-/

@[expose] public section

namespace Curvy.OddCohomology

open Filter ArithmeticSpecialization

/-- The indices are odd primes, with their numerical values given by `val`.
The arithmetic realization hypothesis only involves one prime at a time. -/
theorem sector_product {X I : Type*} (L : Filter X) (ord : X → ℕ) (i : ℕ)
    (val : I → ℕ) (D : I → X → X) (hd : ∀ p, Tendsto (D p) L L)
    (ho : ∀ p, ∀ᶠ x in L, ord (D p x) = ord x)
    (δ : I → Module.End ℚ (Germ L ℚ))
    (hδ : ∀ p g, δ p g = g.compTendsto (D p) (hd p) - g)
    (hc : ∀ p q x, δ p (δ q x) = δ q (δ p x))
    (realize : ∀ k q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      orderOf (3 : ZMod q) = 2^(k+1) * 3^(i+1) →
      ∃ p : I, val p = q ∧ ∀ U ∈ L, ∃ x ∈ U, D p x = x ∧ ord x = 3^(i+1)) :
    ∃ f : (ℕ → ℚ) →ₗ[ℚ] H1 δ hc, Function.Injective f := by
  obtain ⟨q, hq, h⟩ := FrobeniusWitness.witnesses i
  choose p hp seen using fun k => realize k (q k) (h k).1 (h k).2.1 (h k).2.2.1 (h k).2.2.2
  have hinj : Function.Injective p := by
    intro k m he
    exact hq (by rw [← hp, ← hp, he])
  let E := germMap L (sector ord i)
  have he : ∀ r, δ r E = 0 := by
    intro r
    rw [hδ, sector_fixed L ord _ (hd r) (ho r), sub_self]
  refine ⟨_, witnessClasses_injective δ hc E he p hinj ?_⟩
  intro k g c hgc
  rw [hδ] at hgc
  exact fixed_point_test L ord i _ (hd _) (seen k) g c hgc

variable {I K V : Type*} [AddCommGroup V] [Module ℚ V]
variable (δ : I → Module.End ℚ V) (hc : ∀ p q x, δ p (δ q x) = δ q (δ p x))

/-- On any subspace with an invertible scalar difference, the first two
cohomology groups vanish. The primitive is the chosen component divided by c. -/
theorem scalar_contraction (p : I) (c : ℚ) (hn : c ≠ 0) (hs : ∀ v, δ p v = c • v) :
    (∀ v, (∀ r, δ r v = 0) → v = 0) ∧ Function.Surjective (dZero δ hc) := by
  constructor
  · intro v hv
    exact (smul_eq_zero.mp ((hs v).symm.trans (hv p))).resolve_left hn
  · intro z
    refine ⟨c⁻¹ • z.val p, Subtype.ext ?_⟩
    funext q
    change δ q (c⁻¹ • z.val p) = z.val q
    rw [map_smul, z.property q p, hs, inv_smul_smul₀ hn]

/-- Finite signed trace for the detected image. The degree-zero line has
coordinate ℚ. The degree-one space here is the range in the actual quotient.
The return is assumed to fix each detected class. -/
theorem detected_trace [Fintype K] (E : V) (he : ∀ p, δ p E = 0)
    (q : K → I) (hq : Function.Injective q)
    (test : ∀ k x (c : ℚ), δ (q k) x = c • E → c = 0)
    (R : (witnessClasses δ hc E he q).range ≃ₗ[ℚ] (witnessClasses δ hc E he q).range)
    (fixed : ∀ v, R v = v) (m : ℤ) :
    LinearMap.trace ℚ ℚ LinearMap.id - LinearMap.trace ℚ _ (R ^ m).toLinearMap =
      1 - (Fintype.card K : ℚ) := by
  let e := LinearEquiv.ofInjective _ (witnessClasses_injective δ hc E he q hq test)
  have : Module.Finite ℚ (witnessClasses δ hc E he q).range := Module.Finite.equiv e
  have hR : R = 1 := LinearEquiv.ext fixed
  have hm : (R ^ m).toLinearMap = LinearMap.id := by rw [hR, one_zpow]; rfl
  rw [hm, LinearMap.trace_id, LinearMap.trace_id, Module.finrank_self, Nat.cast_one,
    ← e.finrank_eq, Module.finrank_pi]

end Curvy.OddCohomology
