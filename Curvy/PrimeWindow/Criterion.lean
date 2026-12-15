module

public import Curvy.PrimeWindow.Laplace
public import Curvy.WindowEnergy

/-! # From one-sided arithmetic windows to spectral energy

The premise concerns all real y in each selected interval. It is an
open arithmetic input here. No Dirichlet-character variant is assumed.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Filter Real Set SpectralTests Geometry ReturnClasses
noncomputable section

def Upper : Prop := onWindows (fun ε y => remainder y ≤ y ^ ((1:ℝ)/2 + ε))

/-- An individual zero rules out *all* sufficiently late good windows at
every positive exponent strictly below its real part. -/
theorem violations {s : ℂ} (hs : riemannZeta s = 0)
    {θ : ℝ} (hθ : 0 < θ) (hlt : θ < s.re) :
    ∀ᶠ Y : ℝ in atTop, ∃ y ∈ Icc Y (Y ^ ((3:ℝ)/2)), y ^ θ < remainder y := by
  obtain ⟨β,hgap,h⟩ := exists_between hlt
  have hb := h.trans (lt_of_not_ge (fun hh => riemannZeta_ne_zero_of_one_le_re hh hs))
  have he := eventually_violation remainder_growth zeta_transform hθ hgap hb hs h
  filter_upwards [tendsto_log_atTop.eventually he, eventually_gt_atTop 0] with Y hY h0
  obtain ⟨t,⟨hl,hu⟩,ht⟩ := hY
  refine ⟨exp t,⟨(log_le_iff_le_exp h0).mp hl,?_⟩,?_⟩
  · rw [rpow_def_of_pos h0, exp_le_exp]
    linarith
  · rwa [rpow_def_of_pos (exp_pos t),log_exp,mul_comm t]

theorem real_part_le (h : Upper) {s : ℂ} (hs : riemannZeta s = 0) : s.re ≤ 1/2 := by
  by_contra! hh
  obtain ⟨θ,hθ,hlt⟩ := exists_between hh
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.mp (violations hs (by linarith : 0 < θ) hlt)
  obtain ⟨Y,hY,hw⟩ := h (θ-1/2) (by linarith) (max Y₀ 1) (le_max_right _ _)
  obtain ⟨y,hy,hv⟩ := h₀ Y ((le_max_left _ _).trans hY)
  have he := hw y hy
  dsimp only at he
  rw [add_sub_cancel] at he
  exact hv.not_ge he

theorem rh_of_upper (h : Upper) : RiemannHypothesis := by
  let D : Descent.Levels := fun _ => 0
  apply (Descent.rh_iff_spectrum D).mpr
  intro z
  let p := Descent.spectrumEquiv D z
  have le (q : Point) := real_part_le h ((point_iff _).mp q.property).1
  have lower := le (flip p)
  rw [show (flip p).val = 1-p.val from rfl,Complex.sub_re,Complex.one_re] at lower
  change p.val.re = 1/2
  linarith [le p]

/-- The direction is a lower bound in the signed marked model. -/
theorem energy_of_marked (q : Companions.Chain) (K : Marked.Caps) (x v z : ℕ)
    (h : onWindows (fun ε y => √y * (1 + eulerMascheroniConstant - log y) - y ^ ε ≤
      (∑' r, Marked.signed q K x v z (kernel y) r).re)) :
    ∀ N, windowEnergy N ≤ windowMass N :=
  rh_iff_one_step.mp (rh_of_upper ((window_iff q K x v z).mpr h))

end
end Curvy.PrimeWindow
