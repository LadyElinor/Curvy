module

public import Curvy.VerticalComparison

/-! # The phase ratio of a real Gaussian and the two boundary characters -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology MeasureTheory Contour ArchimedeanFactor SpectralTransform
open scoped Real ComplexConjugate
noncomputable section

def gaussian (s : ℂ) := mellin (fun x : ℝ => (Real.exp (-π*x) : ℂ)) (s/2)
def phase (s : ℂ) := gaussian s / gaussian (1-s)

theorem gaussian_eq {s : ℂ} (hs : 0 < s.re) : gaussian s = Gammaℝ s := by
  have h := hasSum_mellin_pi_mul_sq (a := fun _ : Unit => (1 : ℂ)) (r := fun _ => 1)
    (F := fun x => (Real.exp (-π*x) : ℂ)) hs
    (fun t _ => by simp)
    (hasSum_unique _ |>.summable)
  simpa [gaussian] using h.tsum_eq.symm

theorem reflect (u : ℝ) : 1 - critical u = conj (critical u) := by
  simp [critical, map_ofNat]
  ring

theorem phase_unit (u : ℝ) : ‖phase (critical u)‖ = 1 := by
  have hp : 0 < (critical u).re := by norm_num [critical]
  rw [phase, reflect, gaussian_eq hp, gaussian_eq (by simpa using hp),
    Gammaℝ_conj, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr (Gammaℝ_ne_zero_of_re_pos hp))]

theorem phase_derivative (u : ℝ) :
    logDeriv phase (critical u) = ↑(density u) := by
  have hp : 0 < (critical u).re := by norm_num [critical]
  have hq : 0 < (1 - critical u).re := by rw [reflect]; exact hp
  have he : phase =ᶠ[𝓝 (critical u)] fun z => Gammaℝ z / Gammaℝ (1-z) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hp),
      (continuous_re.comp (continuous_const.sub continuous_id)).continuousAt.eventually
        (lt_mem_nhds hq)] with z hz hz'
    change 0 < (1-z).re at hz'
    rw [phase, gaussian_eq hz, gaussian_eq hz']
  have hd {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gammaℝ z := by
    simpa only [inv_inv] using (differentiable_Gammaℝ_inv z).fun_inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
  have hs := (hasDerivAt_id' (critical u)).const_sub (1 : ℂ)
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_fun_div (f := Gammaℝ) (g := fun z => Gammaℝ (1-z)) _
      (Gammaℝ_ne_zero_of_re_pos hp) (Gammaℝ_ne_zero_of_re_pos hq)
      (hd hp) ((hd hq).comp _ hs.differentiableAt),
    logDeriv_fun_comp (f := Gammaℝ) (g := fun z => 1-z) (hd hq) hs.differentiableAt,
    hs.deriv, mul_neg_one, sub_neg_eq_add, reflect, gamma_conj, add_conj, density_eq]

def phaseTerm (g : ℝ → ℂ) :=
  (2 * (π : ℂ))⁻¹ * ∫ u : ℝ, angular g u * logDeriv phase (critical u)

def boundary (g : ℝ → ℂ) :=
  (∫ t : ℝ, exp (-(t : ℂ)/2) * g t) + (∫ t : ℝ, exp ((t : ℂ)/2) * g t)

theorem phaseTerm_eq (g : ℝ → ℂ) : phaseTerm g = realPlace g := by
  simp only [phaseTerm, phase_derivative, realPlace, archTerm]

theorem boundary_eq (g : ℝ → ℂ) : boundary g = poleSum g := by
  rw [poleSum, (pole_moments g).1, (pole_moments g).2, boundary]

end
end Curvy.Geometry
