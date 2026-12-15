module

public import Curvy.ExteriorControl
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Selecting the real factor by rotation and Fourier duality

The added dynamics act on two independent copies of a real profile.
Differentiate rotation invariance to obtain the first-order equation.
Fourier duality at zero fixes the remaining scale. The exterior determinant
data alone are not assumed to imply the two invariances.
-/

@[expose] public section
namespace Curvy.RealStationary
open Filter Topology MeasureTheory Geometry Descent
open scoped Real FourierTransform
noncomputable section

def Rotates (f : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, f (Real.cos t * x - Real.sin t * y) *
    f (Real.sin t * x + Real.cos t * y) = f x * f y

def Dual (f : ℝ → ℝ) : Prop :=
  𝓕 (fun x : ℝ => (f x : ℂ)) = fun x : ℝ => (f x : ℂ)

structure Stationary (f : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ f
  unit : f 0 = 1
  rotates : Rotates f
  dual : Dual f

def standard (x : ℝ) := Real.exp (-π * x^2)

theorem standard_stationary : Stationary standard := by
  refine ⟨by unfold standard; fun_prop, by simp [standard], ?_, ?_⟩
  · intro x y t
    unfold standard
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (-π*(x^2 + y^2)) * Real.sin_sq_add_cos_sq t
  · have h := fourier_gaussian_pi (b := 1) (by simp)
    simpa [Dual, standard, Complex.ofReal_exp] using h

variable {f : ℝ → ℝ}

theorem generator (hd : Differentiable ℝ f) (hr : Rotates f) (x y : ℝ) :
    y * f y * deriv f x = x * f x * deriv f y := by
  have ha := ((Real.hasDerivAt_cos 0).mul_const x).sub ((Real.hasDerivAt_sin 0).mul_const y)
  have hb := ((Real.hasDerivAt_sin 0).mul_const x).add ((Real.hasDerivAt_cos 0).mul_const y)
  have hh := ((hd _).hasDerivAt.comp 0 ha).mul ((hd _).hasDerivAt.comp 0 hb)
  have hc : HasDerivAt (fun _ : ℝ => f x * f y) _ 0 :=
    hh.congr_of_eventuallyEq (Eventually.of_forall fun t => (hr x y t).symm)
  have he := hc.deriv
  simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul,
    sub_zero, zero_add, add_zero, zero_sub, deriv_const] at he
  linarith

theorem shape (hd : Differentiable ℝ f) (h0 : f 0 = 1) (hr : Rotates f) :
    ∃ b : ℝ, ∀ x, f x = Real.exp (-b * x^2) := by
  have hn : ∀ᶠ y in 𝓝[≠] (0:ℝ), f y ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds ((hd 0).continuousAt.eventually_ne (by simp [h0]))
  obtain ⟨y,hy,hy0⟩ := (hn.and self_mem_nhdsWithin).exists
  change y ≠ 0 at hy0
  let b := -deriv f y / (2*y*f y)
  have eq (x : ℝ) : deriv f x + f x * (b*(2*x)) = 0 := by
    unfold b
    field_simp
    linarith [generator hd hr x y]
  let g := fun x => f x * Real.exp (b*x^2)
  have dg (x : ℝ) : HasDerivAt g 0 x := by
    have h := (hd x).hasDerivAt.mul (((hasDerivAt_id' x).pow 2).const_mul b).exp
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    linear_combination -Real.exp (b*x^2) * eq x
  refine ⟨b, fun x => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
    (fun t => (dg t).deriv) x 0
  rw [neg_mul, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']
  simpa [g, h0] using h

theorem mass (h : Dual f) : (∫ x, f x) = f 0 := by
  have he := congrFun h 0
  rw [Real.fourier_real_eq] at he
  simpa [integral_complex_ofReal] using he

theorem unique (h : Stationary f) : f = standard := by
  obtain ⟨b,hb⟩ := shape h.smooth h.unit h.rotates
  have he := (mass h.dual).trans h.unit
  simp_rw [hb] at he
  rw [integral_gaussian] at he
  have hs := Real.sq_sqrt (x := π/b) (by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn.le] at he
    norm_num at he)
  rw [he, one_pow] at hs
  have hn : b ≠ 0 := by intro e; simp [e] at hs
  have hπ : π = b := by simpa using (div_eq_iff hn).mp hs.symm
  funext x
  rw [hb, standard, hπ]

def factor (f : ℝ → ℝ) (s : ℂ) :=
  mellin (fun x : ℝ => (f (Real.sqrt x) : ℂ)) (s/2)

theorem selected (h : Stationary f) : factor f = gaussian := by
  rw [unique h]
  funext s
  unfold factor gaussian mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp [standard, Real.sq_sqrt (le_of_lt (show 0 < x from hx))]

theorem selected_gamma (h : Stationary f) {s : ℂ} (hs : 0 < s.re) :
    factor f s = Complex.Gammaℝ s := by rw [selected h, gaussian_eq hs]

theorem excludes_twist (h : Stationary f) : factor f 2 ≠ otherGaussian 2 := by
  rw [selected_gamma h (by norm_num), otherGaussian, twist_values.2.2.1, zero_mul]
  exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)

def Section (D : Levels) (f : ℝ → ℝ) (a b : E) : Prop :=
  (∀ s : ℂ, 1 < s.re → b.val s = a.val s * (factor f s * ∏' p, forwardFactor D s p)) ∧
  (∀ s : ℂ, s.re < 0 → b.val s = a.val s * (factor f (1-s) * ∏' p, reverseFactor D s p))

theorem section_graph (D : Levels) (h : Stationary f) (a b : E) :
    Section D f a b ↔ ∃! u : E, a = poles * u ∧ b = relation * u := by
  rw [Section, selected h]
  exact section_iff D a b

end
end Curvy.RealStationary
