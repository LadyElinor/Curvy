module
public import ModesWaveBridge
public import ArtinCompareBridge
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import Mathlib.GroupTheory.Perm.Finite

/-! A fixed probability label followed by powers is not the ramified Artin
return law. This is an obstruction to that specific encoding only. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open MeasureTheory ProbabilityTheory NumberField

namespace CurvyAudit

theorem sixth_perm_power (σ : Equiv.Perm (Fin 3)) : σ ^ 6 = 1 := by
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← hc]
  exact pow_card_eq_one

theorem traceCoeff_of_identity_power {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (h : Nat.Primes → Measure G) (ρ : UDual G) (p : Nat.Primes) (j : ℕ+)
    (hp : IsProbabilityMeasure (h p)) (he : ∀ g : G, g ^ j.val = 1) :
    traceCoeff h ρ (p, j) = 1 := by
  rw [traceCoeff_eq_charMoment]
  have e : (fun g : G => g ^ j.val) = fun _ => (1 : G) := funext he
  rw [e, Measure.map_const]
  rw [measure_univ, one_smul, charMoment, integral_dirac,
    show ρ.char 1 = ρ.dim from ρ.urep.char_one]
  exact div_self (by exact_mod_cast (URep.Class.dim_pos_of_simple ρ.property).ne')

/-- In the S3 case, the sixth normalized raw return is 1 for *any* probability
law, whereas a dimension-two character with inertia values 2 and 0 has
normalized Artin return 1/2. All arithmetic identification hypotheses remain. -/
theorem ramified_fixed_law_obstruction {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (e : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3))
    (h : Nat.Primes → Measure Gal(K/ℚ)) (ρ : UDual Gal(K/ℚ)) (v : FinPlace K)
    (hp : IsProbabilityMeasure (h v.p))
    (he : v.ramIdx ℚ = 2) (hf : v.inertiaDeg ℚ = 1)
    (τ : v.inertia ℚ) (hne : τ ≠ 1) (h1 : ρ.char 1 = 2) (hτ : ρ.char τ.val = 0) :
    traceCoeff h ρ (v.p, 6) ≠ artinCoeff ρ.char v 6 / ρ.dim := by
  have ht := traceCoeff_of_identity_power h ρ v.p 6 hp (fun g => by
    apply e.injective
    rw [map_pow, map_one]
    exact sixth_perm_power (e g))
  have ha := artinCoeff_two_standard ρ.char v he hf τ hne h1 hτ 6
  have hd : (ρ.dim : ℂ) = 2 := (show ρ.char 1 = ρ.dim from ρ.urep.char_one).symm.trans h1
  rw [ht, ha, hd]
  norm_num

/-- If the full Artin comparison is available, this ramified prime *must*
be in the omitted set of the raw fixed-label model. The time-indexed full
law is not subject to the fixed-label obstruction. -/
theorem ramified_must_be_omitted {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (e : Gal(K/ℚ) ≃* Equiv.Perm (Fin 3))
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    {w : Kernel ℝ Gal(K/ℚ)} {ρ : UDual Gal(K/ℚ)} {D : ExplicitData}
    (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (hd : IsArtinExplicit ρ.char D) (hm : MatchesFrob K S h) (ha : D.IsAnalytic)
    (v : FinPlace K) (he : v.ramIdx ℚ = 2) (hf : v.inertiaDeg ℚ = 1)
    (τ : v.inertia ℚ) (hne : τ ≠ 1) (h1 : ρ.char 1 = 2) (hτ : ρ.char τ.val = 0) :
    v.p ∈ S := by
  by_contra hn
  have hc := recovered_ramified_standard hs hw hd hm ha v v.p rfl he hf τ hne h1 hτ 6
  have ht := traceCoeff_of_identity_power h ρ v.p 6 (hs.prob v.p) (fun g => by
    apply e.injective
    rw [map_pow, map_one]
    exact sixth_perm_power (e g))
  have hdim : (ρ.dim : ℂ) = 2 := (show ρ.char 1 = ρ.dim from ρ.urep.char_one).symm.trans h1
  rw [hw.fullCoeff_of_notMem ρ hn, ht, hdim, mul_one] at hc
  norm_num at hc

end CurvyAudit
