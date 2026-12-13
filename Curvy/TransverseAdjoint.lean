module

public import Curvy.TransverseEnergy

/-! # The adjoint on residue observables

Haar integration pairs the normalized zero extension with an oppositely
normalized pullback. In rank one this pullback acts on each real residue
observable by Curvy's existing transfer matrix at exactly that depth.
-/

@[expose] public section
namespace Curvy.Transverse
open MeasureTheory Measure Geometry
open scoped ENNReal ComplexConjugate
noncomputable section

variable (p r m : ℕ) [Fact p.Prime]

def amplitude := Real.sqrt ((p : ℝ)^(m*r))

def retreat (g : Grid p r → ℂ) (x : Grid p r) : ℂ :=
  (amplitude p r m)⁻¹ • g (dilation p r m x)

theorem amplitude_pos : 0 < amplitude p r m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold amplitude
  positivity

theorem retreat_push (f : Grid p r → ℂ) :
    retreat p r m (push p r m (amplitude p r m) f) = f := by
  funext x
  rw [retreat, push_apply, inv_smul_smul₀ (amplitude_pos p r m).ne']

theorem push_retreat (g : Grid p r → ℂ) :
    push p r m (amplitude p r m) (retreat p r m g) =
      (Set.range (dilation p r m)).indicator g := by
  funext y
  by_cases hy : y ∈ Set.range (dilation p r m)
  · rw [Set.indicator_of_mem hy]
    obtain ⟨x,rfl⟩ := hy
    rw [push_apply, retreat, smul_inv_smul₀ (amplitude_pos p r m).ne']
  · rw [Set.indicator_of_notMem hy, push_zero p r m _ _ hy]

section
variable [MeasurableSpace (Grid p r)] [BorelSpace (Grid p r)]
variable (μ : Measure (Grid p r)) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]

theorem retreat_integrable (g : Grid p r → ℂ) (hg : Integrable (fun y => ‖g y‖^2) μ) :
    Integrable (fun x => ‖retreat p r m g x‖^2) μ := by
  have he := embedding p r m
  have h := hg.restrict (s := Set.range (dilation p r m))
  rw [← he.map_comap μ, he.integrable_map_iff, comap_dilation] at h
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu := h.smul_measure (c := (p : ℝ≥0∞)^(m*r)) (by finiteness)
  rw [smul_smul, one_div, ENNReal.mul_inv_cancel (pow_ne_zero _ hp) (by finiteness), one_smul] at hu
  simp only [retreat, norm_smul, mul_pow]
  exact hu.const_mul _

theorem adjoint_pairing (f g : Grid p r → ℂ) :
    (∫ y, conj (push p r m (amplitude p r m) f y) * g y ∂μ) =
      ∫ x, conj (f x) * retreat p r m g x ∂μ := by
  let F := fun y => conj (push p r m (amplitude p r m) f y) * g y
  have hi : (Set.range (dilation p r m)).indicator F = F := by
    funext y
    by_cases hy : y ∈ Set.range (dilation p r m)
    · exact Set.indicator_of_mem hy _
    · simp [hy, F, push_zero p r m _ _ hy]
  have he := embedding p r m
  change (∫ y, F y ∂μ) = _
  rw [← hi, integral_indicator he.measurableSet_range, ← he.map_comap μ, he.integral_map,
    comap_dilation, integral_smul_measure, ← integral_smul]
  have ha : (p : ℝ)^(m*r) = amplitude p r m ^ 2 := (Real.sq_sqrt (by positivity)).symm
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, push_apply, retreat, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ha, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr (amplitude_pos p r m).ne'
  field_simp

end

/-- The adjoint restricted to a single residue coordinate at any depth. -/
theorem retreat_cylinder (d : ℕ) (g : Cell p d → ℝ) (x : Grid p 1) :
    retreat p 1 (m+1) (fun y => (g (PadicInt.toZModPow d (y 0)) : ℂ)) x =
      (((transfer p d ^ (m+1)).mulVec g (PadicInt.toZModPow d (x 0)) : ℝ) : ℂ) := by
  have ha : (amplitude p 1 (m+1))⁻¹ = (transfer p d ^ (m+1)).trace := by
    rw [transfer_trace, one_div, amplitude, mul_one]
  rw [retreat, ha, transfer, smul_pow, Matrix.smul_mulVec, Matrix.trace_smul, pull_trace,
    smul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  congr 2
  change g (PadicInt.toZModPow d ((p : ℤ_[p])^(m+1) * x 0)) = _
  rw [map_mul, map_pow, map_natCast]
  simp [Matrix.mulVec, dotProduct, iterate_pull]

end
end Curvy.Transverse
