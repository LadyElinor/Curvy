module

public import Curvy.TransverseHaar
public import Curvy.ResidueTransfer

/-! # Zero extension on the compact transverse model

The return pushes a function into the image subgroup and fills the
complement with zero. Haar mass determines the unique nonnegative
normalization preserving square integrals. This is a proper embedding
at positive time in positive rank.
-/

@[expose] public section
namespace Curvy.Transverse
open MeasureTheory Measure
open scoped ENNReal
noncomputable section

variable (p r m : ℕ) [Fact p.Prime]

def push (c : ℝ) (f : Grid p r → ℂ) (y : Grid p r) : ℂ :=
  c • Function.extend (dilation p r m) f (fun _ => 0) y

theorem push_apply (c : ℝ) (f : Grid p r → ℂ) (x : Grid p r) :
    push p r m c f (dilation p r m x) = c • f x := by
  rw [push, (dilation_injective p r m).extend_apply]

theorem push_zero (c : ℝ) (f : Grid p r → ℂ) {y : Grid p r}
    (hy : y ∉ Set.range (dilation p r m)) : push p r m c f y = 0 := by
  rw [push, Function.extend_apply' _ _ _ hy, smul_zero]

private theorem supported (c : ℝ) (f : Grid p r → ℂ) :
    (Set.range (dilation p r m)).indicator (fun y => ‖push p r m c f y‖^2) =
      fun y => ‖push p r m c f y‖^2 := by
  funext y
  by_cases hy : y ∈ Set.range (dilation p r m)
  · exact Set.indicator_of_mem hy _
  · simp [hy, push_zero p r m c f hy]

/-- In log-prime time the reciprocal mass scales with exponent r. -/
theorem inverse_factor :
    Real.exp ((r : ℝ) * ((m : ℝ) * Real.log p)) = (p : ℝ)^(m*r) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp, pow_mul]

variable [MeasurableSpace (Grid p r)] [BorelSpace (Grid p r)]
variable (μ : Measure (Grid p r)) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]

theorem push_integrable (c : ℝ) (f : Grid p r → ℂ)
    (hf : Integrable (fun x => ‖f x‖^2) μ) :
    Integrable (fun y => ‖push p r m c f y‖^2) μ := by
  have he := embedding p r m
  rw [← supported, integrable_indicator_iff he.measurableSet_range, IntegrableOn,
    ← he.map_comap μ, he.integrable_map_iff, comap_dilation]
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [Function.comp_def, push_apply, norm_smul, mul_pow]
  exact (hf.const_mul _).smul_measure (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ hp))

theorem push_energy (c : ℝ) (f : Grid p r → ℂ) :
    (∫ y, ‖push p r m c f y‖^2 ∂μ) =
      c^2 / (p : ℝ)^(m*r) * ∫ x, ‖f x‖^2 ∂μ := by
  have he := embedding p r m
  rw [← supported, integral_indicator he.measurableSet_range, ← he.map_comap μ, he.integral_map,
    comap_dilation, integral_smul_measure]
  simp only [push_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, smul_eq_mul]
  ring

def Preserves (c : ℝ) : Prop := ∀ f : Grid p r → ℂ, Integrable (fun x => ‖f x‖^2) μ →
  (∫ y, ‖push p r m c f y‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ

theorem preserves_iff {c : ℝ} (hc : 0 ≤ c) :
    Preserves p r m μ c ↔ c = Real.sqrt ((p : ℝ)^(m*r)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [eq_comm (a := c), Real.sqrt_eq_iff_eq_sq (by positivity) hc]
  constructor
  · intro h
    have hu := h (fun _ => 1) (integrable_const _)
    rw [push_energy] at hu
    simp only [norm_one, one_pow, integral_const, probReal_univ, one_smul, mul_one] at hu
    exact ((div_eq_one_iff_eq (by positivity)).mp hu).symm
  · intro h f _
    rw [push_energy, ← h, div_self (by positivity), one_mul]

theorem single_rate_iff (hm : 0 < m) :
    Preserves p r m μ (Real.sqrt ((p : ℝ)^m)) ↔ r = 1 := by
  rw [preserves_iff p r m μ (Real.sqrt_nonneg _),
    Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro h
    have hn : p^m = p^(m*r) := by exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_left hm
      ((Nat.pow_right_injective (Fact.out : p.Prime).two_le hn).symm.trans (Nat.mul_one _).symm)
  · rintro rfl
    simp

/-- Even modulo null sets the range misses the constant one. -/
theorem misses_one (hr : 0 < r) (hm : 0 < m) (c : ℝ) (f : Grid p r → ℂ) :
    ¬ (push p r m c f =ᵐ[μ] (fun _ => 1)) := by
  intro h
  have hall : Set.range (dilation p r m) =ᵐ[μ] Set.univ := by
    filter_upwards [h] with y hy
    have hy' : y ∈ Set.range (dilation p r m) := by
      by_contra h'
      exact zero_ne_one ((push_zero p r m c f h').symm.trans hy)
    exact ⟨fun _ => Set.mem_univ y, fun _ => hy'⟩
  have he := measure_congr hall
  rw [range_mass, measure_univ] at he
  have hp : (1 : ℝ≥0∞) < (p : ℝ≥0∞)^(m*r) := by
    exact_mod_cast one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hm hr).ne'
  exact (ENNReal.div_lt_of_lt_mul (by simpa using hp) : 1 / (p : ℝ≥0∞)^(m*r) < 1).ne he

/-- Numerical correspondence only. The finite pullback and the compact
forward embedding act on different spaces, in opposite directions. -/
theorem transfer_reciprocal (d : ℕ) {c : ℝ} (hc : 0 ≤ c)
    [MeasurableSpace (Grid p 1)] [BorelSpace (Grid p 1)] (ν : Measure (Grid p 1))
    [IsProbabilityMeasure ν] [IsAddLeftInvariant ν] (h : Preserves p 1 (m+1) ν c) :
    (Geometry.transfer p d ^ (m+1)).trace = 1 / c := by
  rw [Geometry.transfer_trace, (preserves_iff p 1 (m+1) ν hc).mp h, mul_one]

end
end Curvy.Transverse
