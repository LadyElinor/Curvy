module

public import Curvy.EdgeEstimate

/-! # The Guinand–Weil formula for real even smooth compact tests -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology Set MeasureTheory SpectralTransform ZeroTail
  ArchimedeanFactor SpectralTests ArithmeticFunction
open scoped Real ContDiff
noncomputable section

variable {g : ℝ → ℝ}

theorem prime_integer_sum (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) : HasSum (fun n => (primeTestTerm g n : ℂ)) (primeSum g) := by
  have hp := prime_integral hg hc he (a := 3/2) (by norm_num)
  have hs : HasSum (packetTerm g) (∑' r, packetTerm g r) := by
    apply hasSum_ofReal.mp
    rw [ofReal_tsum]
    exact hp.summable.hasSum
  rw [reindex, even_eq he] at hs
  exact hasSum_ofReal.mpr hs

/-- The complex argument retains the real part of each zero. The three
components certify prime summation, gamma integrability and zero summation. -/
theorem guinand_weil (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) :
    let h := angular (liftTest g)
    let p := fun n : ℕ => ((-2 * vonMangoldt n / Real.sqrt n * g (Real.log n) : ℝ) : ℂ)
    let a := fun u : ℝ => h u * (((digamma (1/4 + (u : ℂ) * I / 2)).re - Real.log π : ℝ) : ℂ)
    Summable p ∧ Integrable a ∧
    HasSum (fun ρ : ZeroTail.Zero =>
      (analyticOrderNatAt riemannZeta ρ.val : ℂ) * h ((ρ.val - 1/2) / I))
      ((∑' n, p n) + (2 * (π : ℂ))⁻¹ * (∫ u, a u) + 2 * h (I / 2)) := by
  have ht := lift_smooth hg
  have hs := lift_compact hc
  have hp := prime_integer_sum hg hc he
  refine ⟨hp.summable, angular_integrable (hs.toSchwartzMap ht), ?_⟩
  have hz := (JensenCount.zero_sum_unconditional ht hs).1.of_norm.hasSum
  rw [explicit_formula hg hc he, poleSum, pole_sum (lift_even he), ← hp.tsum_eq] at hz
  unfold term order at hz
  simp only [ofReal_natCast] at hz
  exact hz

/-- Remove the real place and the two poles before isolating a prime window. -/
def residual (g : ℝ → ℝ) :=
  (∑' z, term (liftTest g) z) - realPlace (liftTest g) - poleSum (liftTest g)

theorem residual_eq (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) : residual g = primeSum g := by
  rw [residual, explicit_formula hg hc he]; ring

theorem finite_error (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) {B R : ℝ} {N : ℕ} (hb : Function.support g ⊆ Iic B)
    (hn : ⌊Real.exp B⌋₊ ≤ N) (hr : 1 ≤ R) :
    ‖((primeTestSum g N : ℂ) + realPlace (liftTest g) + poleSum (liftTest g)) -
      ∑ z ∈ below R, term (liftTest g) z‖ ≤
      8 * JensenCount.tailRate R * StripDecay.constant (liftTest g) 3 / R ^ 2 := by
  have hp := (hasSum_ofReal.mpr (hasSum_primeTestSum hb hn)).unique (prime_integer_sum hg hc he)
  rw [hp, ← explicit_formula hg hc he]
  exact JensenCount.log_tail (lift_smooth hg) (lift_compact hc) hr

theorem spectral_windows (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) :
    let S := Ioi 0 ∩ Function.support g
    (S ⊆ Iio (Real.log 2) → residual g = 0) ∧
    (S ⊆ Ioo 0 (Real.log 3) → residual g = ↑(-Real.sqrt 2 * Real.log 2 * g (Real.log 2))) ∧
    (S ⊆ Ioo (Real.log 3) (Real.log 5) → residual g = ↑(-Real.log 2 * g (Real.log 4))) ∧
    (S ⊆ Ioo (Real.log 5) (Real.log 7) → residual g = 0) := by
  rw [residual_eq hg hc he, primeSum]
  exact ⟨fun h => by rw [(below_two he h).tsum_eq, ofReal_zero],
    fun h => by rw [(at_two he h).tsum_eq], fun h => by rw [(at_four he h).tsum_eq],
    fun h => by rw [(at_six he h).tsum_eq, ofReal_zero]⟩

end
end Curvy.Contour
