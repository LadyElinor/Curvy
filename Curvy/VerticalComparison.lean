module

public import Curvy.GammaVertical
public import Curvy.PrimeVertical
public import Curvy.JensenCount

/-! # Vertical comparison and the remaining rectangle hypotheses -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set SpectralTransform ArchimedeanFactor
  SpectralTests ZeroTail
open scoped ContDiff Real
noncomputable section

def integrand (g : ℝ → ℂ) (s : ℂ) := logDeriv completedRiemannZeta s * test g s

def primeSum (g : ℝ → ℝ) : ℂ := ↑(∑' r, packetTerm g r)
def realPlace (g : ℝ → ℂ) := archTerm (fun u => angular g u)
def poleSum (g : ℝ → ℂ) := zeroPole g + onePole g

variable {g : ℝ → ℂ}

theorem split_right (g : ℝ → ℂ) (u : ℝ) :
    integrand g (line (3/2) u) =
      gammaPart g (line (3/2) u) + primePart g (line (3/2) u) := by
  have h : 1 < (line (3/2) u).re := by norm_num
  have hn : line (3/2) u ≠ 1 := fun e => by simp [e] at h
  rw [integrand, completed_split (zero_lt_one.trans h) hn (riemannZeta_ne_zero_of_one_lt_re h),
    ← gamma_log_deriv (zero_lt_one.trans h), add_mul]
  rfl

theorem reflected (he : Function.Even g) (u : ℝ) :
    integrand g (line (-1/2) u) = -integrand g (line (3/2) (-u)) := by
  let s := line (3/2) (-u)
  have h : 1 < s.re := by norm_num [s]
  have h₀ : s ≠ 0 := fun e => by norm_num [e] at h
  have h₁ : s ≠ 1 := fun e => by simp [e] at h
  have e : line (-1/2) u = 1 - s := by unfold s line; push_cast; ring
  rw [e, integrand, completed_reflection h₀ h₁, test,
    show (1 - s - 1/2) / I = -((s - 1/2) / I) by ring, angular_even he, neg_mul]
  rfl

theorem right_integrable (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun u => integrand g (line (3/2) u)) := by
  simp_rw [split_right]
  exact (gamma_integrable hg hc (by norm_num)).add (prime_integrable hg hc (by norm_num))

theorem left_integrable (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) : Integrable (fun u => integrand g (line (-1/2) u)) := by
  simp_rw [reflected he]
  exact (right_integrable hg hc).comp_neg.neg

theorem lift_even {f : ℝ → ℝ} (he : Function.Even f) : Function.Even (liftTest f) :=
  fun t => congrArg ofReal (he t)

variable {f : ℝ → ℝ}

theorem right_value (hg : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (he : Function.Even f) :
    (π : ℂ)⁻¹ * vertical (integrand (liftTest f)) (3/2) =
      primeSum f + realPlace (liftTest f) := by
  have h := gamma_integral (lift_smooth hg) (lift_compact hc) (lift_even he)
  have p := prime_integral hg hc he (a := 3/2) (by norm_num)
  unfold vertical
  simp_rw [split_right]
  rw [integral_add (gamma_integrable (lift_smooth hg) (lift_compact hc) (by norm_num))
      (prime_integrable (lift_smooth hg) (lift_compact hc) (by norm_num)), mul_add,
    primeSum, ofReal_tsum, p.tsum_eq, add_comm]
  exact congrArg (_ + ·) h

/-- Both vertical sides with positive boundary orientation, before division by 2πi. -/
theorem vertical_value (hg : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (he : Function.Even f) :
    let F := integrand (liftTest f)
    I * vertical F (3/2) - I * vertical F (-1/2) =
      2 * π * I * (primeSum f + realPlace (liftTest f)) := by
  have h : vertical (integrand (liftTest f)) (-1/2) =
      -vertical (integrand (liftTest f)) (3/2) := by
    unfold vertical
    simp_rw [reflected (lift_even he)]
    rw [integral_neg, integral_neg_eq_self (fun u => integrand (liftTest f) (line (3/2) u)) volume]
  dsimp only
  rw [h, ← right_value hg hc he]
  field_simp
  ring

def FiniteFormula (g : ℝ → ℂ) (R : ℝ) : Prop :=
  boundary (integrand g) (-1/2) (3/2) R =
    2 * π * I * ((∑ z ∈ below R, term g z) - poleSum g)

def EdgeBound (C R : ℝ) (k : ℕ) : Prop :=
  ∀ y : ℝ, |y| = R → ∀ x ∈ uIcc (-1/2 : ℝ) (3/2),
    ‖logDeriv completedRiemannZeta (line x y)‖ ≤ C * |y| ^ k

/-- The two outstanding inputs concern the same sequence of rectangles. -/
theorem comparison_of_rectangles (hg : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : Function.Even f) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hb : ∀ᶠ n in atTop, EdgeBound C (r n) k)
    (hf : ∀ᶠ n in atTop, FiniteFormula (liftTest f) (r n)) :
    (∑' z, term (liftTest f) z) = primeSum f + realPlace (liftTest f) + poleSum (liftTest f) := by
  have ht := lift_smooth hg
  have hs := lift_compact hc
  have hv := boundary_limit (L := logDeriv completedRiemannZeta) ht hs
    (left_integrable ht hs (lift_even he)) (right_integrable ht hs)
    (by rw [uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 3/2)]
        intro x hx; rw [abs_le]; constructor <;> linarith [hx.1,hx.2]) hC hr (k := k) hb
  have hz := (JensenCount.zero_sum_unconditional ht hs).2.1.comp hr
  have hl := (hz.sub_const (poleSum (liftTest f))).const_mul (2 * (π : ℂ) * I)
  have h := tendsto_nhds_unique hv (hl.congr' (hf.mono fun n hn => Eq.symm hn))
  have ha := (vertical_value hg hc he).symm.trans h
  exact sub_eq_iff_eq_add.mp (mul_left_cancel₀ (by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    ha.symm)

end
end Curvy.Contour
