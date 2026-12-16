module

public import Curvy.ContourTest
public import Curvy.SpectralTests

/-! # The prime contribution to the right vertical integral -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory SpectralTransform PacketPrimeTrace SpectralTests
open scoped ContDiff Real
noncomputable section

abbrev Packet := Nat.Primes × ℕ
def time (r : Packet) : ℝ := ((r.2 + 1 : ℕ) : ℝ) * Real.log (r.1.val : ℝ)
def liftTest (g : ℝ → ℝ) (t : ℝ) : ℂ := g t

theorem lift_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (liftTest g) :=
  ofRealCLM.contDiff.comp hg

theorem lift_compact {g : ℝ → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (liftTest g) :=
  hc.comp_left (show ofReal 0 = 0 by simp)

theorem packet_line (r : Packet) (a u : ℝ) :
    laplaceTerm (line a u) r = laplaceTerm a r * exp (-((u : ℂ) * I) * time r) := by
  unfold laplaceTerm time line
  push_cast
  rw [mul_assoc, ← exp_add]
  ring_nf

theorem packet_norm (r : Packet) (a u : ℝ) :
    ‖laplaceTerm (line a u) r‖ = ‖laplaceTerm a r‖ := by
  rw [packet_line, norm_mul, norm_exp]
  simp

theorem packet_center (r : Packet) (a : ℝ) :
    laplaceTerm a r * exp (((a : ℂ) - 1/2) * time r) =
      ↑(Real.log (r.1.val : ℝ) / Real.sqrt ((r.1.val : ℝ) ^ (r.2+1))) := by
  have hp := r.1.property.pos
  have he := (centered_pair (n := (r.1.val : ℝ) ^ (r.2+1)) (by positivity)
    (Real.log (r.1.val : ℝ))).1
  rw [← he, Real.log_pow, ofReal_mul, ofReal_exp]
  unfold laplaceTerm time
  push_cast
  rw [mul_assoc, ← exp_add]
  ring_nf

theorem packet_integral {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) (r : Packet) (a : ℝ) :
    (∫ u : ℝ, laplaceTerm (line a u) r * test (liftTest g) (line a u)) =
      -(π : ℂ) * (packetTerm g r : ℂ) := by
  simp_rw [packet_line, mul_assoc (laplaceTerm a r), integral_const_mul]
  rw [inversion (lift_smooth hg) (lift_compact hc), tilt]
  have hp := packet_center r a
  change _ = -(π : ℂ) * ↑((-(Real.log (r.1.val : ℝ) / Real.sqrt
    ((r.1.val : ℝ) ^ (r.2+1)))) * (g (time r) + g (-time r)))
  rw [he, liftTest, ofReal_mul, ofReal_neg, ofReal_add, ← hp]
  ring

def primePart (g : ℝ → ℂ) (s : ℂ) := logDeriv riemannZeta s * test g s

theorem prime_line (g : ℝ → ℂ) {a : ℝ} (ha : 1 < a) (u : ℝ) :
    HasSum (fun r => laplaceTerm (line a u) r * test g (line a u)) (-primePart g (line a u)) := by
  have h := hasSum_forward (s := line a u) (by simpa [line])
  rw [neg_div, ← logDeriv_apply] at h
  simpa [primePart] using h.mul_right (test g (line a u))

theorem prime_integrable {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {a : ℝ} (ha : 1 < a) : Integrable (fun u => primePart g (line a u)) := by
  obtain ⟨f, hf⟩ := vertical_schwartz hg hc a
  have h := summable_norm_forward (s := a) (by simpa)
  let F := fun r : Packet => fun u => laplaceTerm (line a u) r * test g (line a u)
  have hm (r : Packet) : Continuous (F r) := by
    simp only [F, hf, packet_line]
    fun_prop
  have he : (fun u => primePart g (line a u)) = fun u => -(∑' r, F r u) := by
    funext u
    rw [show ∑' r, F r u = _ from (prime_line g ha u).tsum_eq, neg_neg]
  rw [he]
  apply Integrable.neg
  apply (f.integrable.norm.const_mul (∑' r, ‖laplaceTerm a r‖)).mono'
    ((Measurable.tsum fun r => (hm r).measurable).aestronglyMeasurable)
  filter_upwards with u
  have hn (r : Packet) : ‖F r u‖ = ‖laplaceTerm a r‖ * ‖f u‖ := by
    unfold F
    rw [norm_mul, packet_norm, hf]
  rw [← h.tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (by simp_rw [hn]; exact h.mul_right _)).trans_eq (by simp_rw [hn])

theorem prime_integral {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) {a : ℝ} (ha : 1 < a) :
    HasSum (fun r => (packetTerm g r : ℂ))
      ((π : ℂ)⁻¹ * ∫ u : ℝ, primePart (liftTest g) (line a u)) := by
  obtain ⟨f, hf⟩ := vertical_schwartz (lift_smooth hg) (lift_compact hc) a
  have h := summable_norm_forward (s := a) (by simpa)
  have hi := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun r u => laplaceTerm (line a u) r * test (liftTest g) (line a u))
    (f := fun u => -primePart (liftTest g) (line a u))
    (fun r u => ‖laplaceTerm a r‖ * ‖f u‖)
    (fun r => by simp_rw [hf, packet_line]; exact Continuous.aestronglyMeasurable (by fun_prop))
    (fun r => by filter_upwards with u; rw [norm_mul, packet_norm, hf])
    (by filter_upwards with u; exact h.mul_right _)
    (by simp_rw [h.tsum_mul_right]; exact f.integrable.norm.const_mul _)
    (Eventually.of_forall (prime_line _ ha))
  simp_rw [packet_integral hg hc he, integral_neg] at hi
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simpa [← mul_assoc, hp] using hi.mul_left (-(π : ℂ))⁻¹

end
end Curvy.Contour
