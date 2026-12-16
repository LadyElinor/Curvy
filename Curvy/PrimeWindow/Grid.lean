module

public import Curvy.PrimeWindow.Determinant

/-! # One finite grid per proposed window

Fix a single denominator m at the high end of the window. On each cell
the determinant is constant and the budget is increasing. Test the left
endpoint of the intersection, including a partial first or last cell.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real Filter
noncomputable section

def sample (Y : ℝ) (m N : ℕ) := max Y ((N:ℝ)/m)

/-- All nonlinearity in the test is in its scalar real threshold. -/
def grid (ε Y Z : ℝ) (m : ℕ) :=
  ∀ N ∈ Finset.Icc ⌊m*Y⌋₊ ⌊m*Z⌋₊,
    let y := sample Y m N
    Real.log (N.factorial:ℝ) - m * (mainTerm y + y^((1:ℝ)/2+ε)) ≤ Real.log (layers N m)

variable {Y Z ε y : ℝ} {m N : ℕ}

theorem sample_cell (hY : 1 ≤ Y) (hz : Y ≤ Z) (hm : 0 < m)
    (h : N ∈ Finset.Icc ⌊m*Y⌋₊ ⌊m*Z⌋₊) :
    sample Y m N ∈ Set.Icc Y Z ∧ ⌊m*sample Y m N⌋₊ = N := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : (N:ℝ) ≤ m*Z := by
    have hpos : 0 < N := (Nat.le_floor (show ((1:ℕ):ℝ) ≤ m*Y by
      rw [Nat.cast_one]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hY)).trans hl
    exact (Nat.le_floor_iff' hpos.ne').mp hu
  have lower : (N:ℝ) ≤ m*sample Y m N := by
    rw [mul_comm]; exact (div_le_iff₀ hp).mp (le_max_right _ _)
  refine ⟨⟨le_max_left _ _,?_⟩,le_antisymm ?_ (Nat.le_floor lower)⟩
  · exact max_le hz ((div_le_iff₀ hp).mpr (hn.trans_eq (mul_comm _ _)))
  · unfold sample
    rcases le_total ((N:ℝ)/m) Y with h|h
    · rwa [max_eq_left h]
    · rw [max_eq_right h,mul_div_cancel₀ _ hp.ne',Nat.floor_natCast]

private theorem test_iff (hm : 0 < m) (h : ⌊m*y⌋₊ = N) :
    Real.log (N.factorial:ℝ) - m * (mainTerm y + y^((1:ℝ)/2+ε)) ≤ Real.log (layers N m)
      ↔ scaled m y ≤ y^((1:ℝ)/2+ε) := by
  have hd := divisor_pos N m
  have hl := layers_pos N m
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [← factorial_split N m, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    scaled,h,sub_le_iff_le_add (a := Real.log (divisor N m) / m),div_le_iff₀ hp]
  constructor <;> intro hh <;> linarith

private theorem monotone_budget (h : exp 2 ≤ Y) (hy : Y ≤ y) (he : 0 < ε) :
    mainTerm Y + Y ^ ((1:ℝ)/2+ε) ≤ mainTerm y + y ^ ((1:ℝ)/2+ε) := by
  have hp := (exp_pos 2).trans_le h
  have hl := log_le_log hp hy
  have h₂ : 2 ≤ log Y := (le_log_iff_exp_le hp).mpr h
  apply add_le_add _ (Real.rpow_le_rpow hp.le hy (by linarith))
  simp only [mainTerm,mul_comm (1+eulerMascheroniConstant),← mul_sub]
  exact mul_le_mul hy (by linarith) (by linarith [eulerMascheroniConstant_lt_two_thirds])
    (hp.le.trans hy)

/-- Equivalence for a *fixed* window and positive integer denominator.
This is an exact finite reduction for the rounded quantity. -/
theorem grid_iff (hY : exp 2 ≤ Y) (hz : Y ≤ Z) (hm : 0 < m) (he : 0 < ε) :
    grid ε Y Z m ↔ ∀ y ∈ Set.Icc Y Z, scaled m y ≤ y^((1:ℝ)/2+ε) := by
  have h1 : 1 ≤ Y := by linarith [add_one_le_exp 2]
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · intro h y hy
    let N := ⌊m*y⌋₊
    have hn : N ∈ Finset.Icc ⌊m*Y⌋₊ ⌊m*Z⌋₊ := Finset.mem_Icc.mpr
      ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hy.1 hp.le),
       Nat.floor_mono (mul_le_mul_of_nonneg_left hy.2 hp.le)⟩
    have hx : sample Y m N ≤ y := max_le hy.1 ((div_le_iff₀ hp).mpr
      ((Nat.floor_le (mul_nonneg hp.le (by linarith [hy.1] : 0 ≤ y))).trans_eq (mul_comm _ _)))
    have hb := monotone_budget (hY.trans (le_max_left Y ((N:ℝ)/m))) hx he
    exact (test_iff hm (rfl : ⌊m*y⌋₊ = N)).mp ((sub_le_sub_left
      (mul_le_mul_of_nonneg_left hb hp.le) _).trans (h N hn))
  · intro h N hn
    obtain ⟨hx,heq⟩ := sample_cell h1 hz hm hn
    exact (test_iff hm heq).mpr (h _ hx)

def GridWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ Y₀ : ℝ, 1 ≤ Y₀ → ∃ Y ≥ Y₀,
    grid ε Y (Y ^ ((3:ℝ)/2)) (steps (Y ^ ((3:ℝ)/2)))

private theorem le_window_top (h : 1 ≤ Y) : Y ≤ Y ^ ((3:ℝ)/2) :=
  (Real.rpow_one Y).symm.le.trans (rpow_le_rpow_of_exponent_le h (by norm_num))

theorem upper_iff_grid : Upper ↔ GridWindows := by
  constructor
  · intro h ε he Y₀ h₀
    obtain ⟨Y,hY,hw⟩ := h ε he (max Y₀ (exp 2)) (le_max_of_le_left h₀)
    have h' := (le_max_left _ _).trans hY
    have h1 := h₀.trans h'
    have hz := le_window_top h1
    refine ⟨Y,h',(grid_iff ((le_max_right _ _).trans hY) hz
      (steps_pos (h1.trans hz)) he).mpr (fun y hy => ?_)⟩
    exact (scaled_comparison (h1.trans hy.1)
      ((sqrt_le_sqrt hy.2).trans (Nat.le_ceil _))).1.trans (hw _ hy)
  · intro h ε he Y₀ h₀
    obtain ⟨T,hT⟩ := eventually_atTop.mp (absorb he)
    obtain ⟨Y,hY,hw⟩ := h (ε/2) (half_pos he) (max (max Y₀ T) (exp 2))
      (le_max_of_le_left (le_max_of_le_left h₀))
    obtain ⟨hy,hl⟩ := max_le_iff.mp hY
    obtain ⟨h',ht⟩ := max_le_iff.mp hy
    have h1 := h₀.trans h'
    have hz := le_window_top h1
    have hb := (grid_iff hl hz (steps_pos (h1.trans hz)) (half_pos he)).mp hw
    refine ⟨Y,h',fun y hy => ?_⟩
    apply (scaled_comparison (h1.trans hy.1)
      ((sqrt_le_sqrt hy.2).trans (Nat.le_ceil _))).2.trans
    exact (add_le_add_left (hb y hy) _).trans (hT y (ht.trans hy.1))

theorem rh_of_grid (h : GridWindows) : RiemannHypothesis :=
  rh_of_upper (upper_iff_grid.mpr h)

end
end Curvy.PrimeWindow
