module

public import Curvy.ExteriorComplex
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! # Analytic continuation determines the differential from either end -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex Filter Topology Set
noncomputable section

variable (D : Levels)

theorem forward_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (forwardFactor D s) (riemannZeta s) := by
  simpa only [show forwardFactor D s = fun p : Nat.Primes =>
      (1 - (p.val : ℂ)^(-s))⁻¹ by funext p; simp only [forwardFactor, det_pencil]]
    using riemannZeta_eulerProduct_hasProd hs

theorem reverse_product {s : ℂ} (hs : s.re < 0) :
    HasProd (reverseFactor D s) (riemannZeta (1-s)) := by
  rw [funext (reverse_factor D s)]
  exact forward_product D (by simp; linarith)

theorem right_completed {s : ℂ} (hs : 1 < s.re) :
    rightValue D s = completedRiemannZeta s := by
  have hp : 0 < s.re := by linarith
  have hn : s ≠ 0 := by intro h; simp [h] at hp
  rw [rightValue, (forward_product D hs).tprod_eq, gaussian_eq hp,
    riemannZeta_def_of_ne_zero hn, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hp)]

/-- The comparison with the folded lattice kernel starts here. -/
theorem clear_poles {s : ℂ} (hs : 1 < s.re) :
    s * (s-1) * rightValue D s = symbol s := by
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have h1 : s ≠ 1 := by intro h; norm_num [h] at hs
  have hn := sub_ne_zero.mpr h1
  rw [right_completed D hs, completedRiemannZeta_eq, symbol, folded_eq]
  change s * (s-1) * (completedRiemannZeta₀ s - 1/s - 1/(1-s)) =
    s * (s-1) * completedRiemannZeta₀ s + 1
  rw [show 1-s = -(s-1) by ring]
  field_simp
  ring

def poles : E := shift 0 * shift 1

@[simp] theorem poles_apply (s : ℂ) : poles.val s = s * (s-1) := by
  change (s-0)*(s-1) = _
  rw [sub_zero]

theorem right_iff (a b : E) : Right D a b ↔
    ∀ s : ℂ, s * (s-1) * b.val s = symbol s * a.val s := by
  constructor
  · intro h
    let f : E := poles * b
    let g : E := relation * a
    have hf : AnalyticOnNhd ℂ f.val univ := fun z _ => (diff f).analyticAt z
    have hg : AnalyticOnNhd ℂ g.val univ := fun z _ => (diff g).analyticAt z
    have he : f.val =ᶠ[𝓝 (2 : ℂ)] g.val := by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
      change poles.val s * b.val s = symbol s * a.val s
      rw [poles_apply, h s hs, ← clear_poles D hs]
      ring
    intro s
    rw [← poles_apply]
    exact congrFun (hf.eq_of_eventuallyEq hg he) s
  · intro h s hs
    have hn : s * (s-1) ≠ 0 := mul_ne_zero
      (by intro e; norm_num [e] at hs)
      (sub_ne_zero.mpr (by intro e; norm_num [e] at hs))
    apply mul_left_cancel₀ hn
    rw [h, ← clear_poles D hs]
    ring

theorem left_iff (a b : E) : Left D a b ↔ Right D a b := by
  rw [mirror_left, right_iff, right_iff]
  have symm (s : ℂ) : symbol (1-s) = symbol s := by
    unfold symbol
    rw [folded_eq]
    change (1-s) * (1-s-1) * completedRiemannZeta₀ (1-s) + 1 =
      s * (s-1) * completedRiemannZeta₀ s + 1
    rw [completedRiemannZeta₀_one_sub]
    ring
  constructor <;> intro h s <;> specialize h (1-s) <;>
    simp only [mirror_apply, sub_sub_cancel, symm] at * <;> linear_combination h

/-- Holomorphy of the output forces both input moments to vanish. -/
theorem moments {a b : E} (h : Right D a b) : a.val 0 = 0 ∧ a.val 1 = 0 := by
  have he := (right_iff D a b).mp h
  constructor
  · simpa [symbol] using (he 0).symm
  · simpa [symbol] using (he 1).symm

theorem moments_iff (a : E) : (a.val 0 = 0 ∧ a.val 1 = 0) ↔ poles ∣ a := by
  constructor
  · rintro ⟨h0,h1⟩
    obtain ⟨f,hf⟩ := factor_at a 0
    rw [h0, map_zero, sub_zero] at hf
    have he : f.val 1 = 0 := by
      rw [hf] at h1
      change (1-0)*f.val 1 = 0 at h1
      simpa using h1
    obtain ⟨g,hg⟩ := factor_at f 1
    rw [he, map_zero, sub_zero] at hg
    exact ⟨g, by rw [hf, hg, poles, mul_assoc]⟩
  · rintro ⟨g,rfl⟩
    change poles.val 0 * g.val 0 = 0 ∧ poles.val 1 * g.val 1 = 0
    simp

/-- Cancellation in the algebra of entire functions. -/
theorem cancel_entire {u f g : E} {z : ℂ} (hu : u.val z ≠ 0)
    (h : u * f = u * g) : f = g := by
  have hf : AnalyticOnNhd ℂ f.val univ := fun w _ => (diff f).analyticAt w
  have hg : AnalyticOnNhd ℂ g.val univ := fun w _ => (diff g).analyticAt w
  apply Subtype.ext
  apply hf.eq_of_eventuallyEq hg (z₀ := z)
  filter_upwards [(diff u).continuous.continuousAt.eventually_ne hu] with w hw
  apply mul_left_cancel₀ hw
  exact congrArg (fun v : E => v.val w) h

theorem pole_cancel {f g : E} (h : poles * f = poles * g) : f = g :=
  cancel_entire (z := 2) (u := poles) (by norm_num) h

theorem theta_cancel {f g : E} (h : relation * f = relation * g) : f = g :=
  cancel_entire (z := 0) (u := relation) (show symbol 0 ≠ 0 by simp [symbol]) h

theorem right_graph (a b : E) :
    Right D a b ↔ ∃ f : E, a = poles * f ∧ b = relation * f := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (moments_iff a).mp (moments D h)
    refine ⟨f,hf,pole_cancel ?_⟩
    apply Subtype.ext
    funext z
    change poles.val z * b.val z = poles.val z * (symbol z * f.val z)
    have he := (right_iff D a b).mp h z
    rw [hf] at he
    change _ = symbol z * (poles.val z * f.val z) at he
    rw [← poles_apply] at he
    rw [he]
    ring
  · rintro ⟨f,rfl,rfl⟩
    apply (right_iff D _ _).mpr
    intro s
    change s * (s-1) * (symbol s * f.val s) = symbol s * (poles.val s * f.val s)
    rw [poles_apply]
    ring

theorem section_iff (a b : E) :
    (a,b) ∈ sections D ↔ ∃! f : E, a = poles * f ∧ b = relation * f := by
  change (Right D a b ∧ Left D a b) ↔ _
  rw [left_iff, and_self, right_graph]
  exact ⟨fun ⟨f,hf⟩ => ⟨f,hf,fun _ hg => pole_cancel (hg.1.symm.trans hf.1)⟩,
    fun h => h.exists⟩

theorem normalized_unique (b : E) : (poles,b) ∈ sections D ↔ b = relation := by
  rw [section_iff]
  constructor
  · rintro ⟨f,⟨hf,hb⟩,_⟩
    have : f = 1 := pole_cancel (hf.symm.trans (mul_one _).symm)
    rwa [this, mul_one] at hb
  · rintro rfl
    exact ⟨1, by simp, fun f hf => pole_cancel (hf.1.symm.trans (mul_one _).symm)⟩

end
end Curvy.Descent
