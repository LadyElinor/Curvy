module

public import Curvy.ReturnRigidity
public import Curvy.RiemannBridge
public import Curvy.TraceSymmetry

/-! # Bounded positive returns on aggregate height windows

The bound can depend on the cutoff, but must hold for every positive
integer time. Reflection supplies the other half of the critical strip.
This is a criterion, with no unconditional estimate of that kind assumed.
-/

@[expose] public section
namespace Curvy.Geometry
open Complex SpectralSupport
noncomputable section

/-- Retain the whole window, including both signs of the height. -/
def heightWindow (N : ℕ) : Finset Point :=
  (ZeroTail.below N).map toZero.symm.toEmbedding

theorem in_some_window (p : Point) : ∃ N, p ∈ heightWindow N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (ZeroTail.height (toZero p))
  exact ⟨N, Finset.mem_map.mpr ⟨toZero p, ZeroTail.mem_below.mpr hN.le,
    toZero.symm_apply_apply p⟩⟩

/-- Sum actual graded flow traces at time `m` before taking the norm. -/
def windowTrace (N m : ℕ) : ℂ :=
  ∑ p ∈ heightWindow N, (graded p.val (flow m)).trace

def stepBase (p : Point) : ℂ := exp (p.val - 1/2)

theorem window_expansion (N m : ℕ) :
    windowTrace N m =
      ∑ p ∈ heightWindow N, (depth p.val : ℂ) * stepBase p ^ m := by
  apply Finset.sum_congr rfl
  intro p _
  rw [flow_trace, stepBase, ← Complex.exp_nat_mul, Complex.ofReal_natCast, mul_comm (p.val - 1/2)]

/-- Sampling may identify distinct points. Their positive lengths add. -/
theorem grouped_depth_ne_zero {F : Finset Point} {p : Point} (hp : p ∈ F) :
    grouped F stepBase (fun q => (depth q.val : ℂ)) (stepBase p) ≠ 0 := by
  have pos (q : Point) : 0 < (depth q.val : ℝ) := by
    rw [depth_eq q]
    exact ZeroTail.order_pos (toZero q)
  have h : 0 < ∑ q ∈ F with stepBase q = stepBase p, (depth q.val : ℝ) :=
    Finset.sum_pos (fun q _ => pos q) ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  simpa [grouped, Complex.ofReal_sum] using (Complex.ofReal_ne_zero.mpr h.ne')

theorem bounded_window_half_plane {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, 0 < m → ‖windowTrace N m‖ ≤ C) {p : Point} (hp : p ∈ heightWindow N) :
    p.val.re ≤ 1/2 := by
  have hb := trace_comparison (I := heightWindow N) (x := stepBase)
    (w := fun q => (depth q.val : ℂ)) (T := windowTrace N)
    hC zero_lt_one (by simpa using h) (fun m _ => window_expansion N m) le_rfl
  have he := hb.1 _ (Finset.mem_image_of_mem stepBase hp) (grouped_depth_ne_zero hp)
  simpa [stepBase, norm_exp, Real.exp_le_one_iff, sub_nonpos] using he

/-- The constant is local to the window. No uniformity in N, simplicity,
negative-time input or access to singletons is required. -/
theorem rh_iff_bounded_window_traces :
    RiemannHypothesis ↔ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, 0 < m → ‖windowTrace N m‖ ≤ C := by
  let D : Descent.Levels := fun _ => 0
  rw [Descent.rh_iff_spectrum D]
  constructor
  · intro h N
    refine ⟨∑ p ∈ heightWindow N, ‖(depth p.val : ℂ)‖,
      Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
    intro m _
    rw [window_expansion]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro p _
    have he : p.val.re = 1/2 := h ((Descent.spectrumEquiv D).symm p)
    simp [norm_pow, stepBase, norm_exp, he]
  · intro h z
    have left (p : Point) : p.val.re ≤ 1/2 := by
      obtain ⟨N, hp⟩ := in_some_window p
      obtain ⟨C, hC, hb⟩ := h N
      exact bounded_window_half_plane hC hb hp
    let p := Descent.spectrumEquiv D z
    have hf : (1 - p.val).re ≤ 1/2 := left (Geometry.flip p)
    rw [sub_re, one_re] at hf
    change p.val.re = 1/2
    linarith [left p]

end
end Curvy.Geometry
