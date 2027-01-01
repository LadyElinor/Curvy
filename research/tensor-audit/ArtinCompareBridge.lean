module
public import ArtinLocalBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinCompare
import OAI.NumberTheory.Langlands.Explicit.Uniqueness

/-! Specialize the actual comparison, with every arithmetic and spectral
premise retained. The independently checked recurrence instance is used. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open MeasureTheory ProbabilityTheory NumberField

namespace CurvyAudit

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
  {w : Kernel ℝ Gal(K/ℚ)} {ρ : UDual Gal(K/ℚ)} {D : ExplicitData}

/-- Once the comparison hypotheses hold, the coefficient is recovered even
at a ramified or omitted prime, with every repetition counted. -/
theorem recovered_ramified_standard (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (hd : IsArtinExplicit ρ.char D) (hm : MatchesFrob K S h) (ha : D.IsAnalytic)
    (v : FinPlace K) (q : Nat.Primes) (hp : v.p = q)
    (he : v.ramIdx ℚ = 2) (hf : v.inertiaDeg ℚ = 1)
    (τ : v.inertia ℚ) (hne : τ ≠ 1) (h1 : ρ.char 1 = 2) (hτ : ρ.char τ.val = 0)
    (j : ℕ+) :
    fullCoeff w ρ (q, j) = 1 := by
  let : Explicit.Uniqueness := Explicit.uniqueness
  rw [(compare_artin hs hw hd hm ha).2, hd.coeff v hp]
  exact artinCoeff_two_standard ρ.char v he hf τ hne h1 hτ j

/-- At a real embedding the conjugation element is the identity; a rank-two
character then has two zero shifts and no shift by one. -/
theorem standard_real_shifts {χ : Gal(K/ℚ) → ℂ} (hd : IsArtinExplicit χ D)
    {φ : K →+* ℂ} (hc : ComplexEmbedding.IsConj φ (1 : Gal(K/ℚ)))
    (h1 : χ 1 = 2) (f : ℂ → ℂ) :
    D.shiftSum f = 2 * f 0 := by
  rw [hd.shiftSum hc, h1]
  ring

/-- Under the specified arithmetic place and character data, the conductor
term is exactly log 229. This does not construct the Galois field or its Artin
data. -/
theorem standard_logQ_229 {χ : Gal(K/ℚ) → ℂ} (hd : IsArtinExplicit χ D)
    (q : Nat.Primes) (hq : q.val = 229)
    (v : Nat.Primes → FinPlace K) (hv : ∀ p, (v p).p = p)
    (hu : ∀ p, p ≠ q → (v p).ramIdx ℚ = 1)
    (he : (v q).ramIdx ℚ = 2) (τ : (v q).inertia ℚ)
    (hne : τ ≠ 1) (h1 : χ 1 = 2) (hτ : χ τ.val = 0) :
    D.logQ = Real.log 229 := by
  have odd : ¬ (v q).p.val ∣ 2 := by
    rw [hv q, hq]
    norm_num
  have charge := artinCharge_two_standard χ (v q) he odd τ hne h1 hτ
  rw [hv q] at charge
  rw [logQ_single_ramified hd q v hv hu charge, logPrime, hq]
  norm_num

end CurvyAudit
