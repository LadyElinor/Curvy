module

public import Curvy.PrimeOrders.Frequencies
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! # The two-layer integral on the degree-twelve cover

An affine majorant on each of three fixed intervals gives a sharp
upper bound for *all* weights when the two breakpoints obey the
logarithmic balance equation. Equality is attained by the weight that
makes the three affine pieces meet. This uses the isolated lower test
from §4, without presupposing a period-ring realization.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.Isolated

open MeasureTheory Real Set Frequencies

def density (c d w z : ℝ) := two (w*z) c d / z^2

/-- The order profile has mass 3/2. The charge is paid once. -/
def gain (S c d w : ℝ) :=
  ((∫ z in (1:ℝ)..4, density c d w z) - S*w) / (3/2)

variable {l r x y w c d S : ℝ}

private theorem positive (hl : 0 < l) (hr : 0 < r) {z : ℝ} (hz : z ∈ uIcc l r) :
    0 < z := (lt_min hl hr).trans_le hz.1

private theorem integrable (hl : 0 < l) (hr : 0 < r) (c d w : ℝ) :
    IntervalIntegrable (density c d w) volume l r := by
  apply ContinuousOn.intervalIntegrable
  unfold density two
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun _ hz => pow_ne_zero _ (positive hl hr hz).ne')

private theorem affine (hl : 0 < l) (hr : 0 < r) (a b : ℝ) :
    (∫ z in l..r, (a*z+b)/z^2) = (a*log r-b/r) - (a*log l-b/l) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => a*log z-b/z) ?_ ?_
  · intro z hz
    have h := (positive hl hr hz).ne'
    have dh := ((hasDerivAt_log h).const_mul a).sub
      ((hasDerivAt_const z b).div (hasDerivAt_id' z) h)
    convert dh using 1
    field_simp
    ring
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ hz => pow_ne_zero _ (positive hl hr hz).ne')).intervalIntegrable

private theorem piece (hl : 0 < l) (hlr : l ≤ r) (a b : ℝ)
    (h : ∀ z ∈ Icc l r, two (w*z) c d ≤ a*z+b) :
    let B := (a*log r-b/r) - (a*log l-b/l)
    (∫ z in l..r, density c d w z) ≤ B ∧
    ((∀ z ∈ Icc l r, a*z+b ≤ two (w*z) c d) →
      (∫ z in l..r, density c d w z) = B) := by
  have hr := hl.trans_le hlr
  dsimp only
  rw [← affine hl hr]
  constructor
  · apply intervalIntegral.integral_mono_on hlr (integrable hl hr c d w)
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun _ hz => pow_ne_zero _ (positive hl hr hz).ne')).intervalIntegrable
    · exact fun z hz => div_le_div_of_nonneg_right (h z hz) (sq_nonneg _)
  · intro h'
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlr]
    exact fun z hz => congrArg (fun v => v/z^2) ((h z hz).antisymm (h' z hz))

/-- A pair of breakpoints certifies the integral bound, even for
weights whose own breakpoints would lie outside the test interval. -/
theorem support (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 4)
    (hs : log x + log y - log 4 = S) (w : ℝ) :
    let B := (d/x + (2*c-d)/y - c/2) / (3/2)
    gain S c d w ≤ B ∧
    (0 ≤ w → w*x = d → w*y = 2*c-d → gain S c d w = B) := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  have a := piece (w:=w) (c:=c) (d:=d) zero_lt_one hx w 0
    (fun z _ => by simp [two])
  have b := piece (w:=w) (c:=c) (d:=d) hx' hxy 0 d
    (fun z _ => by simp [two])
  have e := piece (w:=w) (c:=c) (d:=d) hy' hy (-w) (2*c)
    (fun z _ => by unfold two; rw [neg_mul,neg_add_eq_sub]; exact
      (min_le_right _ _).trans (min_le_right _ _))
  have h₄ : (0:ℝ) < 4 := by norm_num
  unfold gain
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable zero_lt_one hy' c d w) (integrable hy' h₄ c d w),
    ← intervalIntegral.integral_add_adjacent_intervals
      (integrable zero_lt_one hx' c d w) (integrable hx' hy' c d w)]
  have eq : ((w*log x-0/x - (w*log 1-0/1) + (0*log y-d/y - (0*log x-d/x)) +
      (-w*log 4-2*c/4 - (-w*log y-2*c/y))) - S*w) / (3/2) =
      (d/x + (2*c-d)/y - c/2) / (3/2) := by
    rw [← hs,log_one]
    ring
  dsimp only
  rw [← eq]
  constructor
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (add_le_add (add_le_add a.1 b.1) e.1) le_rfl) (by norm_num)
  · intro hw hwx hwy
    have hcd : d ≤ c := by linarith [mul_le_mul_of_nonneg_left hxy hw]
    rw [a.2 ?_,b.2 ?_,e.2 ?_]
    · intro z hz
      have ha := mul_le_mul_of_nonneg_left hz.1 hw
      unfold two
      rw [le_min_iff,le_min_iff]
      exact ⟨by linarith, by constructor <;> linarith⟩
    · intro z hz
      have hb := mul_le_mul_of_nonneg_left hz.1 hw
      have := mul_le_mul_of_nonneg_left hz.2 hw
      simp only [two,le_min_iff,zero_mul,zero_add]
      constructor
      · linarith
      · exact ⟨le_rfl, by linarith⟩
    · intro z hz
      have := mul_le_mul_of_nonneg_left hz.2 hw
      simp only [two,le_min_iff,add_zero]
      exact ⟨le_rfl,by constructor <;> linarith⟩

/-- An unmeasured mark at weight zero pays precisely half of a
nonpositive derivative bound in this test. -/
theorem off (S : ℝ) {d : ℝ} (hd : d ≤ 0) : gain S 0 d 0 = d/2 := by
  have h : density 0 d 0 = fun z => (0*z+d)/z^2 := by
    ext z
    simp [density,two,min_eq_left hd,min_eq_right hd]
  rw [gain,h,affine zero_lt_one (by norm_num)]
  ring

end Curvy.PrimeOrders.Isolated
end
