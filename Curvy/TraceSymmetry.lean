module

public import Curvy.ThetaTrace
public import Curvy.GaussianPhase
public import Curvy.ResidueTransfer

/-! # Orientation reversal and symmetrization for arbitrary real time tests -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology MeasureTheory Contour ArchimedeanFactor SpectralTransform SpectralTests
open scoped Real ComplexConjugate ContDiff
noncomputable section

theorem symbol_flip (s : ℂ) : symbol (1-s) = symbol s := by
  rw [symbol_eq, regular, regular, completedRiemannZeta₀_one_sub]
  ring

def flip : Point ≃ Point where
  toFun p := ⟨1-p.val, by rw [spectrum, symbol_flip]; exact (spectrum _).mp p.property⟩
  invFun p := ⟨1-p.val, by rw [spectrum, symbol_flip]; exact (spectrum _).mp p.property⟩
  left_inv p := Subtype.ext (sub_sub_cancel _ _)
  right_inv p := Subtype.ext (sub_sub_cancel _ _)

theorem depth_flip (s : ℂ) : depth (1-s) = depth s := by
  have ha : AnalyticAt ℂ (fun z => 1-z) s := analyticAt_const.sub analyticAt_id
  have hd := (hasDerivAt_id' s).const_sub (1 : ℂ)
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := symbol) ha
    (by rw [hd.deriv]; simp)
  rw [show symbol ∘ (fun z => 1-z) = symbol from funext symbol_flip] at h
  exact congrArg ENat.toNat h.symm

variable {g : ℝ → ℝ}

theorem symm_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (symmetrize g) := by
  unfold symmetrize
  fun_prop

theorem symm_compact (hc : HasCompactSupport g) : HasCompactSupport (symmetrize g) := by
  unfold symmetrize
  simp_rw [div_eq_mul_inv]
  exact
    (hc.add (hc.comp_homeomorph (Homeomorph.neg ℝ))).mul_right (f' := fun _ => (2 : ℝ)⁻¹)

theorem symm_even (g : ℝ → ℝ) : Function.Even (symmetrize g) := by
  intro t
  simp [symmetrize, add_comm]

theorem symm_test (hg : Continuous g) (hc : HasCompactSupport g) (s : ℂ) :
    test (liftTest (symmetrize g)) s = (test (liftTest g) s + test (liftTest g) (1-s))/2 := by
  let F (z : ℂ) (t : ℝ) := exp ((z-1/2)*t) * liftTest g t
  have hi (z : ℂ) : Integrable (F z) :=
    (show Continuous (F z) by unfold F liftTest; fun_prop).integrable_of_hasCompactSupport
      (lift_compact hc).mul_left
  rw [test_eq, test_eq, test_eq]
  change _ = ((∫ t, F s t) + (∫ t, F (1-s) t))/2
  rw [← integral_neg_eq_self (F (1-s)) volume, ← integral_add (hi s) (hi (1-s)).comp_neg,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  unfold F liftTest symmetrize
  push_cast
  rw [show (1-s-1/2)*(-t : ℂ) = (s-1/2)*t by ring]
  ring

theorem symm_block (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (p : Point) :
    block (lift_smooth (symm_smooth hg)).continuous (lift_compact (symm_compact hc)) p =
      (block (lift_smooth hg).continuous (lift_compact hc) p +
       block (lift_smooth hg).continuous (lift_compact hc) (flip p))/2 := by
  have h {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (q : Point) :
      block hf hs q = (depth q.val : ℂ) * test f q.val := by
    rw [block, integrated, graded_trace, test_eq]
  rw [h, h, h, symm_test hg.continuous hc, show (flip p).val = 1-p.val from rfl, depth_flip]
  ring

theorem symm_poles (hg : Continuous g) (hc : HasCompactSupport g) :
    poleSum (liftTest (symmetrize g)) = poleSum (liftTest g) := by
  have h (f : ℝ → ℂ) : poleSum f = test f 0 + test f 1 := by
    rw [poleSum, (pole_moments f).1, (pole_moments f).2, test_eq, test_eq]
    simp only [show ∀ t : ℂ, (0-1/2)*t = -t/2 by intro; ring,
      show ∀ t : ℂ, (1-1/2)*t = t/2 by intro; ring]
  rw [h, h, symm_test hg hc, symm_test hg hc, sub_zero, sub_self]
  ring

theorem symm_arch (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    realPlace (liftTest (symmetrize g)) = realPlace (liftTest g) := by
  let F (u : ℝ) := angular (liftTest g) u * (density u : ℂ)
  have hi : Integrable F := angular_integrable ((lift_compact hc).toSchwartzMap (lift_smooth hg))
  have ht (f : ℝ → ℂ) (u : ℝ) : test f (critical u) = angular f u := by
    simpa [line, critical] using test_center f u
  have he (u : ℝ) :
      angular (liftTest (symmetrize g)) u * (density u : ℂ) = (F u + F (-u))/2 := by
    have hs : critical (-u) = conj (critical u) := by simp [critical, map_ofNat]
    have hd : density (-u) = density u := by
      rw [density_eq, density_eq, hs, gamma_conj, conj_re]
    unfold F
    rw [← ht, symm_test hg.continuous hc, reflect, ← hs, ht, ht, hd]
    ring
  simp only [realPlace, archTerm, he]
  rw [integral_div, integral_add hi hi.comp_neg, integral_neg_eq_self F volume, add_self_div_two]

theorem symm_return (D : Packet → ℕ) (g : ℝ → ℝ) (r : Packet) :
    returnTerm D (symmetrize g) r = returnTerm D g r := by
  rw [return_eq, return_eq]
  simp only [packetTerm, symmetrize, neg_neg]
  ring

end
end Curvy.Geometry
