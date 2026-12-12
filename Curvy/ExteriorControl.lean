module

public import Curvy.ExteriorTrace

/-! # A control for the real-place hypothesis

Keeping all the finite determinants, reflection and the phase on the
strip does not characterize the global cohomology.
-/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex ArchimedeanFactor Topology Filter
noncomputable section

def twist : E := ⟨fun s => 1-s*(s-1)/2, by change Differentiable ℂ _; fun_prop⟩

theorem twist_values :
    twist.val 0 = 1 ∧ twist.val 1 = 1 ∧ twist.val 2 = 0 ∧ twist.val (-1) = 0 := by
  norm_num [twist]

theorem twist_symm (s : ℂ) : twist.val (1-s) = twist.val s := by
  simp only [twist]
  ring

theorem twist_ne {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : twist.val s ≠ 0 := by
  intro h
  have he : (s-2)*(s+1) = 0 := by
    change 1-s*(s-1)/2 = 0 at h
    linear_combination -2*h
  rcases mul_eq_zero.mp he with hs | hs
  · rw [sub_eq_zero.mp hs] at h1
    norm_num at h1
  · rw [show s = -1 by linear_combination hs] at h0
    norm_num at h0

def otherGaussian (s : ℂ) := twist.val s * gaussian s

def otherPhase (s : ℂ) := otherGaussian s / otherGaussian (1-s)

theorem phase_unchanged {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    otherPhase s = phase s := by
  rw [otherPhase, otherGaussian, otherGaussian, twist_symm,
    mul_div_mul_left _ _ (twist_ne h0 h1), phase]

theorem density_unchanged (u : ℝ) :
    logDeriv otherPhase (critical u) = ↑(density u) := by
  have he : otherPhase =ᶠ[𝓝 (critical u)] phase := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
      (show 0 < (critical u).re by norm_num [critical])),
      continuous_re.continuousAt.eventually (gt_mem_nhds
        (show (critical u).re < 1 by norm_num [critical]))] with z ha hb
    exact phase_unchanged ha hb
  rw [(logDeriv_congr_nhds he).self_of_nhds, phase_derivative]

variable (D : Levels)

/-- Change just the archimedean factor in both exterior equations. -/
def otherSection (a b : E) : Prop :=
  (∀ s : ℂ, 1 < s.re → b.val s =
    a.val s * (otherGaussian s * ∏' p, forwardFactor D s p)) ∧
  (∀ s : ℂ, s.re < 0 → b.val s =
    a.val s * (otherGaussian (1-s) * ∏' p, reverseFactor D s p))

theorem other_iff (a b : E) : otherSection D a b ↔ Right D (twist * a) b := by
  rw [← and_self (Right D (twist * a) b)]
  conv_rhs => rhs; rw [← left_iff]
  unfold otherSection Right Left
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> intro s hs
  · rw [h s hs, otherGaussian, rightValue]
    change _ = (twist.val s * a.val s) * _
    ring
  · rw [k s hs, otherGaussian, twist_symm, leftValue]
    change _ = (twist.val s * a.val s) * _
    ring
  · rw [h s hs, otherGaussian, rightValue]
    change (twist.val s * a.val s) * _ = _
    ring
  · rw [k s hs, otherGaussian, twist_symm, leftValue]
    change (twist.val s * a.val s) * _ = _
    ring

theorem other_graph (a b : E) :
    otherSection D a b ↔ ∃ f : E, a = poles * f ∧ b = (twist * relation) * f := by
  rw [other_iff]
  constructor
  · intro h
    have hm := moments D h
    change twist.val 0 * a.val 0 = 0 ∧ twist.val 1 * a.val 1 = 0 at hm
    rw [twist_values.1, twist_values.2.1, one_mul, one_mul] at hm
    obtain ⟨f,rfl⟩ := (moments_iff a).mp hm
    obtain ⟨g,hg,hb⟩ := (right_graph D _ _).mp h
    rw [mul_left_comm] at hg
    rw [← pole_cancel hg] at hb
    exact ⟨f,rfl,by rw [hb]; ring⟩
  · rintro ⟨f,rfl,rfl⟩
    exact (right_graph D _ _).mpr ⟨twist*f, by ring, by ring⟩

theorem extra_point :
    IsUnit (descend D (shift 2)) ∧
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({twist * relation} : Set E)) (shift 2)) := by
  constructor
  · by_contra hn
    have h := ((spec_iff D 2).mp hn).2.2
    norm_num at h
  · let J := Ideal.span ({twist * relation} : Set E)
    intro hu
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    obtain ⟨g,rfl⟩ := (Ideal.Quotient.mk_surjective (I := J)) v
    have h : Ideal.Quotient.mk J (shift 2 * g - 1) = 0 := by
      exact sub_eq_zero.mpr hv
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have he := congrArg (fun f : E => f.val 2) hq
    change (2-2)*g.val 2 - 1 = twist.val 2 * symbol 2 * q.val 2 at he
    simp [twist_values.2.2.1] at he

end
end Curvy.Descent
