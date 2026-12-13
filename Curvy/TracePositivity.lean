module

public import Curvy.WindowEnergy

/-! # Positive definiteness from aggregate traces

The Hermitian Toeplitz kernel uses only the trace at zero and positive
integer times. Within each fixed height window even two-time tests suffice.
The proof that these tests always pass would require new input.
-/

@[expose] public section
namespace Curvy.Geometry
open Complex Finset
open scoped ComplexConjugate
noncomputable section

theorem trace_zero_time (N : ℕ) : windowTrace N 0 = (windowMass N : ℂ) := by
  simp [window_expansion, windowMass]

def traceKernel (N i j : ℕ) : ℂ :=
  if i ≤ j then windowTrace N (j-i) else conj (windowTrace N (i-j))

def traceForm (N : ℕ) (F : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ i ∈ F, ∑ j ∈ F, conj (a i) * traceKernel N i j * a j

def TracePositive (N : ℕ) : Prop :=
  ∀ (F : Finset ℕ) (a : ℕ → ℂ), 0 ≤ (traceForm N F a).re

private theorem unit_shift {z : ℂ} (hz : ‖z‖ = 1) {i j : ℕ} (h : i ≤ j) :
    conj (z^i) * z^j = z^(j-i) := by
  calc
    _ = conj (z^i) * (z^i * z^(j-i)) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ = _ := by rw [← mul_assoc, conj_mul', norm_pow, hz]; simp

theorem kernel_factor {N : ℕ} (h : windowEnergy N ≤ windowMass N) (i j : ℕ) :
    traceKernel N i j = ∑ p ∈ heightWindow N,
      (depth p.val : ℂ) * (conj (stepBase p ^ i) * stepBase p ^ j) := by
  have hu (p : Point) (hp : p ∈ heightWindow N) : ‖stepBase p‖ = 1 := by
    rw [step_norm, (energy_upper_iff N).mp h p hp, sub_self, Real.exp_zero]
  unfold traceKernel
  split
  next hij =>
    rw [window_expansion]
    exact sum_congr rfl fun p hp => by rw [unit_shift (hu p hp) hij]
  next hij =>
    rw [window_expansion, map_sum]
    apply sum_congr rfl
    intro p hp
    rw [← unit_shift (hu p hp) (le_of_not_ge hij), map_mul, conj_natCast, map_mul,
      starRingEnd_self_apply, mul_comm (stepBase p ^ j)]

theorem trace_squares {N : ℕ} (h : windowEnergy N ≤ windowMass N)
    (F : Finset ℕ) (a : ℕ → ℂ) :
    traceForm N F a = ((∑ p ∈ heightWindow N,
      (depth p.val : ℝ) * ‖∑ i ∈ F, a i * stepBase p ^ i‖^2 : ℝ) : ℂ) := by
  simp only [traceForm, kernel_factor h, mul_sum, sum_mul]
  rw [ofReal_sum]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [ofReal_mul, ofReal_natCast, ofReal_pow, ← conj_mul', map_sum]
  simp only [sum_mul, mul_sum, map_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem trace_positive_of_upper {N : ℕ} (h : windowEnergy N ≤ windowMass N) :
    TracePositive N := by
  intro F a
  rw [trace_squares h, ofReal_re]
  exact sum_nonneg fun p _ => mul_nonneg (depth_pos p).le (sq_nonneg _)

/-- An explicit test at 0 and m. The coefficient at 0 is the measured trace. -/
def witness (N m : ℕ) (i : ℕ) : ℂ :=
  if i = 0 then windowTrace N m else -(‖windowTrace N m‖ : ℂ)

theorem witness_value (N : ℕ) {m : ℕ} (hm : 0 < m) :
    (traceForm N {0,m} (witness N m)).re =
      2 * ‖windowTrace N m‖^2 * (windowMass N - ‖windowTrace N m‖) := by
  have h : (traceForm N {0,m} (witness N m)) =
      ((2 * ‖windowTrace N m‖^2 * (windowMass N - ‖windowTrace N m‖) : ℝ) : ℂ) := by
    simp only [traceForm, sum_pair hm.ne, witness, ite_eq_right hm.ne', traceKernel,
      le_refl, Nat.zero_le, ite_true, ite_eq_right (not_le.mpr hm), Nat.sub_self, Nat.sub_zero,
      trace_zero_time, map_neg, conj_ofReal, ofReal_mul, ofReal_pow, ofReal_sub, ofReal_ofNat]
    linear_combination ((windowMass N : ℂ) - 2 * (‖windowTrace N m‖ : ℂ)) * (conj_mul' (windowTrace N m))
  rw [h, ofReal_re]

theorem witness_iff (N : ℕ) {m : ℕ} (hm : 0 < m) :
    0 ≤ (traceForm N {0,m} (witness N m)).re ↔ ‖windowTrace N m‖ ≤ windowMass N := by
  rw [witness_value N hm]
  constructor
  · intro h
    by_contra! hbig
    have ht := (mass_nonneg N).trans_lt hbig
    exact (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hbig)).not_ge h
  · intro h
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

theorem sharp_bound_iff (N : ℕ) :
    (∀ m : ℕ, 0 < m → ‖windowTrace N m‖ ≤ windowMass N) ↔
      windowEnergy N ≤ windowMass N := by
  constructor
  · intro h
    apply (energy_upper_iff N).mpr
    intro p hp
    have hu := bounded_window_half_plane (mass_nonneg N) h hp
    have hl : (1-p.val).re ≤ 1/2 :=
      bounded_window_half_plane (mass_nonneg N) h (window_flip.mpr hp)
    rw [sub_re, one_re] at hl
    linarith
  · intro h m hm
    exact (witness_iff N hm).mp (trace_positive_of_upper h _ _)

theorem trace_positive_iff (N : ℕ) :
    TracePositive N ↔ windowEnergy N ≤ windowMass N := by
  refine ⟨fun h => (sharp_bound_iff N).mp ?_, trace_positive_of_upper⟩
  exact fun m hm => (witness_iff N hm).mp (h _ _)

theorem rh_iff_trace_positive : RiemannHypothesis ↔ ∀ N, TracePositive N := by
  simp_rw [trace_positive_iff]
  exact rh_iff_one_step

theorem rh_iff_sharp_bound : RiemannHypothesis ↔
    ∀ N m : ℕ, 0 < m → ‖windowTrace N m‖ ≤ windowMass N := by
  simp_rw [sharp_bound_iff]
  exact rh_iff_one_step

end
end Curvy.Geometry
