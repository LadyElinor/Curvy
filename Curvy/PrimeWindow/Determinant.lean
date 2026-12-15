module

public import Curvy.PrimeWindow.Rounding

/-! # Testing the determinant mechanism

A nonzero integer determinant divisible by the forced product cannot be
smaller in absolute value. The diagonal walk attains the lower bound even
for the product of column sums. Thus arbitrary mark choices and row
mixing do not improve the minimum under this divisibility condition.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset Matrix Filter Real
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An upper bound with no use of cancellation in the determinant. -/
def columnCost (A : Matrix I I ℤ) := ∏ j, ∑ i, (A i j).natAbs

theorem det_le_columns (A : Matrix I I ℤ) : A.det.natAbs ≤ columnCost A := by
  classical
  let f (σ : I → I) := ∏ i, (A (σ i) i).natAbs
  let e (σ : Equiv.Perm I) := (σ : I → I)
  have he : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  rw [columnCost,Fintype.prod_sum (fun j i => (A i j).natAbs),Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  change _ ≤ ∑ σ : I → I, f σ
  refine le_trans ?_ (sum_le_sum_of_subset (f := f) (subset_univ (univ.image e)))
  rw [sum_image he.injOn]
  apply sum_le_sum
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    simp [h,f,e,Int.natAbs_prod]

theorem squeeze {d : ℕ} (A : Matrix I I ℤ) (hn : A.det ≠ 0) (hd : (d:ℤ) ∣ A.det) :
    d ≤ A.det.natAbs ∧ A.det.natAbs ≤ columnCost A := by
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at h
  exact ⟨Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h,det_le_columns A⟩

variable {N m : ℕ}

theorem columns_dvd (A : Matrix (Row N) (Row N) ℤ)
    (h : ∀ i j, (jump j.val:ℤ)^(N/j.val-m) ∣ A i j) :
    (divisor N m:ℤ) ∣ A.det := by
  choose b hb using h
  let B := Matrix.of b
  let v (j : Row N) := (jump j.val:ℤ)^(N/j.val-m)
  have he : A = Matrix.of (fun i j => v j * B i j) := by ext i j; exact hb i j
  rw [he,Matrix.det_mul_row,divisor,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [← prod_coe_sort]
  exact dvd_mul_right _ _

theorem auxiliary_cost (N m : ℕ) (u : ℕ → ℕ) :
    columnCost (auxiliary N m u) = divisor N m := by
  unfold columnCost auxiliary experiment
  simp only [Matrix.diagonal_apply, walk_sub,sub_zero,mul_one]
  rw [divisor,← prod_coe_sort (Ioc 0 N) (fun n => jump n ^ (N/n-m))]
  apply prod_congr rfl
  intro j _
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

def budget (ε y : ℝ) := steps y * (mainTerm y + y^((1:ℝ)/2+ε))

/-- The remaining estimate expressed using only factorials, LCMs and
elementary real functions. -/
def layerBound (ε y : ℝ) :=
  Real.log ((size y).factorial:ℝ) - budget ε y ≤ Real.log (layers (size y) (steps y))

def certificate (ε y : ℝ) :=
  ∃ A : Matrix (Row (size y)) (Row (size y)) ℤ, A.det ≠ 0 ∧
    (divisor (size y) (steps y):ℤ) ∣ A.det ∧ Real.log (columnCost A) ≤ budget ε y

theorem layer_iff (ε y : ℝ) :
    layerBound ε y ↔ Real.log (divisor (size y) (steps y)) ≤ budget ε y := by
  have hd := divisor_pos (size y) (steps y)
  have hl := layers_pos (size y) (steps y)
  rw [layerBound,← factorial_split (size y) (steps y),Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem certificate_iff (ε y : ℝ) : certificate ε y ↔ layerBound ε y := by
  rw [layer_iff]
  have hd := divisor_pos (size y) (steps y)
  constructor
  · rintro ⟨A,hn,hv,ha⟩
    have h := squeeze A hn hv
    exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (h.1.trans h.2))).trans ha
  · intro h
    refine ⟨auxiliary _ (steps y) (fun _ => 0),?_,?_,?_⟩
    · rw [auxiliary_det]; positivity
    · rw [auxiliary_det]
    · rwa [auxiliary_cost]

theorem layer_excess {y : ℝ} (hy : 1 ≤ y) (ε : ℝ) :
    layerBound ε y ↔ excess y ≤ y ^ ((1:ℝ)/2+ε) := by
  have hp : (0:ℝ) < steps y := by exact_mod_cast steps_pos hy
  rw [layer_iff,excess,scaled,size,sub_le_iff_le_add,div_le_iff₀ hp,budget,add_comm _ (mainTerm _),
    mul_comm (steps y : ℝ) (mainTerm y + _)]

theorem absorb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, y ^ ((1:ℝ)/2+ε/2) + (Real.log 4 + 4) * √y ≤ y ^ ((1:ℝ)/2+ε) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hε)).eventually
      (eventually_ge_atTop (1 + (Real.log 4 + 4)))] with y hy he
  have hp : 0 < y := by linarith
  have hh : 1 ≤ y ^ (ε/2) := Real.one_le_rpow hy (half_pos hε).le
  have h : y ^ (ε/2) + (Real.log 4 + 4) ≤ y ^ ε := by
    rw [show y ^ ε = y ^ (ε/2) * y ^ (ε/2) by rw [← Real.rpow_add hp]; ring_nf]
    nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ y ^ (ε/2)),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  rw [Real.rpow_add hp,Real.rpow_add hp,← sqrt_eq_rpow,mul_comm (Real.log 4 + 4),← mul_add]
  exact mul_le_mul_of_nonneg_left h (sqrt_nonneg _)

/-- The reverse direction uses a later window at half the requested
epsilon, so the rounding error costs no exponent. -/
theorem upper_iff_layers : Upper ↔ onWindows layerBound := by
  constructor
  · intro h ε he Y₀ h₀
    obtain ⟨Y,hY,hw⟩ := h ε he Y₀ h₀
    refine ⟨Y,hY,fun y hy => ?_⟩
    have h1 := h₀.trans (hY.trans hy.1)
    exact (layer_excess h1 ε).mpr ((comparison h1).1.trans (hw y hy))
  · intro h ε he Y₀ h₀
    obtain ⟨T,hT⟩ := eventually_atTop.mp (absorb he)
    obtain ⟨Y,hY,hw⟩ := h (ε/2) (half_pos he) (max Y₀ T) (le_max_of_le_left h₀)
    have h' := (le_max_left _ _).trans hY
    refine ⟨Y,h',fun y hy => ?_⟩
    have h1 := h₀.trans (h'.trans hy.1)
    apply (comparison h1).2.trans
    exact (add_le_add_left ((layer_excess h1 _).mp (hw y hy)) _).trans
      (hT y ((le_max_right _ _).trans (hY.trans hy.1)))

theorem upper_iff_certificate : Upper ↔ onWindows certificate := by
  rw [upper_iff_layers,show certificate = layerBound from
    funext fun ε => funext fun y => propext (certificate_iff ε y)]

theorem rh_of_layers (h : onWindows layerBound) : RiemannHypothesis :=
  rh_of_upper (upper_iff_layers.mpr h)

theorem rh_of_certificate (h : onWindows certificate) : RiemannHypothesis :=
  rh_of_upper (upper_iff_certificate.mpr h)

end
end Curvy.PrimeWindow
