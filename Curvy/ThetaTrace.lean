module

public import Curvy.ThetaLayers
public import Curvy.GuinandWeil

/-! # Comparison of the algebraic trace with the completed zero divisor -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology MeasureTheory SpectralTransform Contour
open scoped ContDiff
noncomputable section

def Point := {p : ℂ // ¬IsUnit (delta p)}

variable {g : ℝ → ℂ}

def integrated (hg : Continuous g) (hc : HasCompactSupport g) : Space :=
  project ⟨fun s => ∫ t : ℝ, exp ((s-1/2)*t) * g t, by
    change Differentiable ℂ _
    rw [← funext (test_eq g)]
    exact Contour.entire hg hc⟩

def block (hg : Continuous g) (hc : HasCompactSupport g) (p : Point) :=
  (graded p.val (integrated hg hc)).trace

theorem flow_trace (p : Point) (t : ℝ) :
    (graded p.val (flow t)).trace = (depth p.val : ℂ) * exp ((p.val-1/2)*t) := by
  unfold flow
  rw [graded_trace]

theorem block_integral (hg : Continuous g) (hc : HasCompactSupport g) (p : Point) :
    block hg hc p = ∫ t : ℝ, (graded p.val (flow t)).trace * g t := by
  unfold block integrated
  rw [graded_trace]
  simp only [flow_trace, mul_assoc, integral_const_mul]

theorem symbol_eq : symbol = regular := by
  funext s
  rw [symbol, folded_eq]
  rfl

theorem point_iff (s : ℂ) : ¬IsUnit (delta s) ↔
    riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  rw [spectrum, symbol_eq]
  refine ⟨regular_zero_strip, fun ⟨hz,hl,hu⟩ => ?_⟩
  have hn : s ≠ 1 := by intro h; simp [h] at hu
  rw [← (regular_diff.analyticAt s).analyticOrderAt_ne_zero, JensenCount.same_order hl hu]
  exact (analyticOn_riemannZeta s hn).analyticOrderAt_ne_zero.mpr hz

def toZero : Point ≃ ZeroTail.Zero where
  toFun p := ⟨_, (point_iff _).mp p.property⟩
  invFun z := ⟨_, (point_iff _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem depth_eq (p : Point) : depth p.val = analyticOrderNatAt riemannZeta p.val := by
  have hp := (point_iff _).mp p.property
  rw [depth, symbol_eq, analyticOrderNatAt, JensenCount.same_order hp.2.1 hp.2.2]
  rfl

theorem block_eq (hg : Continuous g) (hc : HasCompactSupport g) (p : Point) :
    block hg hc p = ZeroTail.term g (toZero p) := by
  unfold block integrated
  rw [graded_trace, depth_eq, ZeroTail.term, ZeroTail.order, ofReal_natCast]
  change _ * (∫ t : ℝ, exp ((p.val-1/2)*t) * g t) = _ * test g p.val
  rw [test_eq]
  rfl

theorem trace_sum (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasSum (block hg.continuous hc) (∑' z, ZeroTail.term g z) := by
  rw [show block hg.continuous hc = ZeroTail.term g ∘ toZero from
    funext (block_eq _ _), Equiv.hasSum_iff]
  exact (JensenCount.zero_sum_unconditional hg hc).1.of_norm.hasSum

theorem exhaustion (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {ι : Type*} {l : Filter ι} {S : ι → Finset Point} (hS : Tendsto S l atTop) :
    Tendsto (fun i => ∑ p ∈ S i, block hg.continuous hc p) l
      (𝓝 (∑' z, ZeroTail.term g z)) :=
  (trace_sum hg hc).comp hS

end
end Curvy.Geometry
