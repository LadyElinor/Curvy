module

public import Curvy.WindowGrowth
public import Curvy.SpectralEnergy

/-! # One vector, one step, and whole height windows

The functional equation forces the energy of the evolved unit to be
at least its initial energy. Its excess is a sum of nonnegative squares
and is monotone in the cutoff. The upper inequality remains open.
-/

@[expose] public section
namespace Curvy.Geometry
open Complex Finset
noncomputable section

def windowMass (N : ℕ) : ℝ := ∑ p ∈ heightWindow N, (depth p.val : ℝ)

def windowEnergy (N : ℕ) : ℝ :=
  ∑ p ∈ heightWindow N, (depth p.val : ℝ) * ‖stepBase p‖^2

theorem depth_pos (p : Point) : 0 < (depth p.val : ℝ) := by
  rw [depth_eq p]
  exact ZeroTail.order_pos (toZero p)

theorem mass_nonneg (N : ℕ) : 0 ≤ windowMass N :=
  sum_nonneg fun p _ => (depth_pos p).le

theorem window_mem {N : ℕ} {p : Point} : p ∈ heightWindow N ↔ |p.val.im| ≤ N := by
  rw [heightWindow, mem_map_equiv, ZeroTail.mem_below]
  rfl

theorem window_flip {N : ℕ} {p : Point} :
    flip p ∈ heightWindow N ↔ p ∈ heightWindow N := by
  rw [window_mem, window_mem, show (flip p).val = 1-p.val from rfl]
  simp

theorem step_norm (p : Point) : ‖stepBase p‖ = Real.exp (p.val.re - 1/2) := by
  simp [stepBase, norm_exp]

theorem reciprocal (p : Point) : ‖stepBase p‖ * ‖stepBase (flip p)‖ = 1 := by
  rw [step_norm, step_norm, ← Real.exp_add, Real.exp_eq_one_iff,
    show (flip p).val = 1-p.val from rfl, sub_re, one_re]
  ring

theorem balanced_iff (p : Point) :
    ‖stepBase p‖ = ‖stepBase (flip p)‖ ↔ p.val.re = 1/2 := by
  rw [step_norm, step_norm, Real.exp_injective.eq_iff,
    show (flip p).val = 1-p.val from rfl, sub_re, one_re]
  constructor <;> intro h <;> linarith

theorem reflected_energy (N : ℕ) :
    (∑ p ∈ heightWindow N, (depth p.val : ℝ) * ‖stepBase (flip p)‖^2) = windowEnergy N := by
  apply sum_bij' (fun p _ => flip p) (fun p _ => flip p)
    (fun _ hp => window_flip.mpr hp) (fun _ hp => window_flip.mpr hp)
    (fun p _ => flip.left_inv p) (fun p _ => flip.left_inv p)
  intro p _
  rw [show (flip p).val = 1-p.val from rfl, depth_flip]

def imbalance (p : Point) : ℝ :=
  (depth p.val : ℝ) * (‖stepBase p‖ - ‖stepBase (flip p)‖)^2

theorem imbalance_nonneg (p : Point) : 0 ≤ imbalance p :=
  mul_nonneg (depth_pos p).le (sq_nonneg _)

theorem imbalance_zero (p : Point) : imbalance p = 0 ↔ p.val.re = 1/2 := by
  rw [imbalance, mul_eq_zero, or_iff_right (depth_pos p).ne', sq_eq_zero_iff,
    sub_eq_zero, balanced_iff]

theorem excess_identity (N : ℕ) :
    2 * (windowEnergy N - windowMass N) = ∑ p ∈ heightWindow N, imbalance p := by
  rw [show 2 * (windowEnergy N - windowMass N) =
    windowEnergy N + windowEnergy N - 2 * windowMass N by ring]
  conv_lhs => lhs; rhs; rw [← reflected_energy]
  rw [windowEnergy, windowMass, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold imbalance
  linear_combination 2 * (depth p.val : ℝ) * reciprocal p

theorem energy_lower (N : ℕ) : windowMass N ≤ windowEnergy N := by
  have h := excess_identity N
  linarith [show 0 ≤ ∑ p ∈ heightWindow N, imbalance p from
    sum_nonneg fun p _ => imbalance_nonneg p]

theorem excess_mono : Monotone (fun N => windowEnergy N - windowMass N) := by
  intro M N h
  have sub : heightWindow M ⊆ heightWindow N := fun _ hp =>
    window_mem.mpr ((window_mem.mp hp).trans (Nat.cast_le.mpr h))
  have hsum := sum_le_sum_of_subset_of_nonneg sub
    (f := imbalance) (fun p _ _ => imbalance_nonneg p)
  rw [← excess_identity, ← excess_identity] at hsum
  exact le_of_mul_le_mul_left hsum (by norm_num : (0:ℝ) < 2)

theorem energy_upper_iff (N : ℕ) :
    windowEnergy N ≤ windowMass N ↔ ∀ p ∈ heightWindow N, p.val.re = 1/2 := by
  have h : windowEnergy N ≤ windowMass N ↔ (∑ p ∈ heightWindow N, imbalance p) = 0 := by
    rw [← excess_identity]
    constructor <;> intro h <;> linarith [energy_lower N]
  rw [h, sum_eq_zero_iff_of_nonneg (fun p _ => imbalance_nonneg p)]
  simp_rw [imbalance_zero]

theorem rh_iff_one_step :
    RiemannHypothesis ↔ ∀ N, windowEnergy N ≤ windowMass N := by
  let D : Descent.Levels := fun _ => 0
  rw [Descent.rh_iff_spectrum D]
  constructor
  · intro h N
    exact (energy_upper_iff N).mpr fun p _ => h ((Descent.spectrumEquiv D).symm p)
  · intro h z
    obtain ⟨N,hN⟩ := in_some_window (Descent.spectrumEquiv D z)
    exact (energy_upper_iff N).mp (h N) _ hN

/-- A vanishing *absolute* allowance along arbitrarily large cutoffs suffices.
The allowance cannot be divided by window mass in this argument. -/
theorem rh_iff_small_excess :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M,
      windowEnergy N - windowMass N < ε := by
  rw [rh_iff_one_step]
  constructor
  · exact fun h _ hε M => ⟨M, le_rfl, lt_of_le_of_lt (sub_nonpos.mpr (h M)) hε⟩
  · intro h M
    by_contra! hpos
    obtain ⟨N,hN,hsmall⟩ := h _ (sub_pos.mpr hpos) M
    exact (excess_mono hN).not_gt hsmall

variable (D : Descent.Levels)

def spectrumWindow (N : ℕ) : Finset (Descent.Spec D) :=
  (heightWindow N).map (Descent.spectrumEquiv D).symm.toEmbedding

theorem initial_energy (N : ℕ) :
    Descent.energy (spectrumWindow D N) 1 = windowMass N := by
  rw [Descent.energy, spectrumWindow, sum_map, windowMass]
  apply sum_congr rfl
  intro p _
  rw [map_one, norm_one, one_pow, mul_one, Descent.length_eq]
  rfl

theorem evolved_energy (N : ℕ) :
    Descent.energy (spectrumWindow D N) (Descent.evolution D 1) = windowEnergy N := by
  rw [Descent.energy, spectrumWindow, sum_map, windowEnergy]
  apply sum_congr rfl
  intro p _
  rw [Descent.length_eq]
  change (depth p.val : ℝ) * ‖exp ((p.val - 1/2) * ((1 : ℝ) : ℂ))‖^2 = _
  rw [ofReal_one, mul_one]
  rfl

theorem rh_iff_unit_contraction :
    RiemannHypothesis ↔ ∀ N,
      Descent.energy (spectrumWindow D N) (Descent.evolution D 1) ≤
        Descent.energy (spectrumWindow D N) 1 := by
  simp_rw [evolved_energy, initial_energy]
  exact rh_iff_one_step

end
end Curvy.Geometry
