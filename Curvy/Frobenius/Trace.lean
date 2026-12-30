module

public import Curvy.Frobenius.Dirichlet
public import Curvy.Frobenius.LocalSeries
public import Curvy.ExteriorTrace

/-! # Trace comparisons for represented prime circles

The exterior sums use their respective open half-planes. At the centre
we only sample individual coefficients against a compactly supported
test. The global spectral identity here is for the trivial line.
-/

@[expose] public section
namespace Curvy.Frobenius
open Geometry Descent Contour PacketPrimeTrace
open scoped ContDiff LSeries.notation
noncomputable section

namespace Circle
variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable (S : Circle G ι) (D : Levels)

theorem right_series [Finite G] {s : ℂ} (hs : 1 < s.re) :
    HasSum (S.rightReturn D s) (-LSeries (weightedCoefficient S.character) s) := by
  rw [funext (S.right_packet D s)]
  exact (S.packet_series hs).neg

theorem left_series [Finite G] {s : ℂ} (hs : s.re < 0) :
    HasSum (S.leftReturn D s) (LSeries (weightedCoefficient S.dual.character) (1-s)) := by
  rw [funext (S.left_packet D s)]
  exact S.dual.packet_series (by simp; linarith)

/-- Regrouping is justified by the sum on the full set of prime powers. -/
theorem right_log_series [Finite G] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => logDeriv (S.rightFactor p (D p)) s)
      (-LSeries (weightedCoefficient S.character) s) :=
  (S.right_series D hs).prod_fiberwise fun p => (S.right_log p D (by linarith)).2

theorem left_log_series [Finite G] {s : ℂ} (hs : s.re < 0) :
    HasSum (fun p => logDeriv (S.leftFactor p (D p)) s)
      (LSeries (weightedCoefficient S.dual.character) (1-s)) :=
  (S.left_series D hs).prod_fiberwise fun p => S.left_log p D (by linarith)

/-- Exact cutoff on logarithmic time. No smoothness, parity or trace bound is needed. -/
theorem signed_cutoff {g : ℝ → ℝ} {R : ℝ} {N : ℕ}
    (hs : Function.support g ⊆ Set.Icc (-R) R) (hn : ⌊Real.exp R⌋₊ ≤ N) :
    HasSum (S.signed D g)
      (∑ r ∈ (Finset.Iic N).preimage primePower primePower_injective.injOn, S.signed D g r) := by
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  have hn' : N < primePower r := by simpa using hr
  have hp : (0 : ℝ) < primePower r := by exact_mod_cast Nat.zero_le N |>.trans_lt hn'
  have ht : R < time r := by
    rw [show time r = Real.log (primePower r) by simp [time, primePower, Real.log_pow]]
    exact (Real.lt_log_iff_exp_lt hp).mpr ((Nat.floor_lt (Real.exp_pos R).le).mp (hn.trans_lt hn'))
  have h₁ := Function.support_subset_iff'.mp hs (time r) (fun h => ht.not_ge h.2)
  have h₂ := Function.support_subset_iff'.mp hs (-time r) (fun h => (neg_lt_neg ht).not_ge h.1)
  simp [signed, h₁, h₂]

theorem signed_summable {g : ℝ → ℝ} (hc : HasCompactSupport g) :
    Summable (S.signed D g) := by
  obtain ⟨a, ha⟩ := hc.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  have h : Function.support g ⊆ Set.Icc (-(max (-a) b)) (max (-a) b) := by
    intro t ht
    have h' := subset_tsupport g ht
    exact ⟨(neg_le.mp (le_max_left (-a) b)).trans (ha h'), (hb h').trans (le_max_right _ _)⟩
  exact (S.signed_cutoff D h le_rfl).summable

end Circle

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (D : Levels)

theorem cyclotomic_euler (p : Nat.Primes) (X : ℂ) :
    (cyclotomic χ).euler p X = 1 - X * χ p.val := by
  rw [Circle.euler, cyclotomic_matrix, Matrix.det_fin_one]
  simp

/-- Forward exterior sign is opposite to the sign of the packet trace. -/
theorem cyclotomic_right {s : ℂ} (hs : 1 < s.re) :
    HasSum ((cyclotomic χ).rightReturn D s) (deriv (LSeries ↗χ) s / LSeries ↗χ s) := by
  rw [funext ((cyclotomic χ).right_packet D s)]
  simpa only [neg_div, neg_neg] using (cyclotomic_packet χ hs).neg

theorem cyclotomic_left {s : ℂ} (hs : s.re < 0) :
    HasSum ((cyclotomic χ).leftReturn D s)
      (-deriv (LSeries ↗(χ⁻¹)) (1-s) / LSeries ↗(χ⁻¹) (1-s)) := by
  rw [funext ((cyclotomic χ).left_packet D s), cyclotomic_dual]
  exact cyclotomic_packet χ⁻¹ (by simp; linarith)

theorem cyclotomic_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p => (cyclotomic χ).rightFactor p (D p) s) (LSeries ↗χ s) := by
  simp only [Circle.rightFactor, Circle.det_right, cyclotomic_euler,
    mul_comm ((_:ℂ)^(-s))]
  exact χ.LSeries_eulerProduct_hasProd hs

theorem cyclotomic_left_product {s : ℂ} (hs : s.re < 0) :
    HasProd (fun p => (cyclotomic χ).leftFactor p (D p) s) (LSeries ↗(χ⁻¹) (1-s)) := by
  simp only [Circle.left_reflection, cyclotomic_dual]
  exact cyclotomic_product χ⁻¹ D (by simp; linarith)

theorem scalar_packet {s : ℂ} (hs : 1 < s.re) :
    HasSum (scalar.packet s) (-deriv riemannZeta s / riemannZeta s) := by
  rw [show scalar.packet s = laplaceTerm s by funext r; simp [Circle.packet]]
  exact hasSum_forward hs

@[simp] theorem scalar_dual_character (r : Packet) : scalar.dual.character r = 1 := by
  simp [Circle.character, Circle.localMatrix, Circle.dual, scalar]

theorem scalar_signed (g : ℝ → ℝ) : scalar.signed D g = signedCoefficient D g := by
  funext r
  simp only [Circle.signed, Circle.right_factor, Circle.left_factor, scalar_character,
    scalar_dual_character, one_mul, signedCoefficient]

/-- Recover the old cohomological trace with its actual boundary and phase terms. -/
theorem scalar_determinant_trace {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Summable (scalar.signed D g) ∧
    HasSum (contribution D (liftTest g))
      ((∑' r, scalar.signed D g r) + phaseTerm (liftTest g) +
        (boundaryMatrix D (multiplier (lift_smooth hg).continuous (lift_compact hc))).trace) := by
  rw [scalar_signed]
  exact determinant_trace D hg hc

end
end Curvy.Frobenius
