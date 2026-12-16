module

public import Curvy.TraceSymmetry

/-! # Local and global trace comparison on real time tests -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology MeasureTheory Contour SpectralTransform SpectralTests Set
open scoped Real ContDiff
noncomputable section

variable {g : ℝ → ℝ}

def localTrace (D : Packet → ℕ) (g : ℝ → ℝ) : ℂ :=
  (∑' r, (returnTerm D g r : ℂ)) + phaseTerm (liftTest g) + boundary (liftTest g)

theorem local_parts (D : Packet → ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasSum (fun r => (returnTerm D g r : ℂ)) (primeSum (symmetrize g)) ∧
    Integrable (fun u : ℝ => angular (liftTest g) u *
      logDeriv phase (ArchimedeanFactor.critical u)) := by
  constructor
  · simp_rw [← symm_return D g]
    exact return_sum D (symm_smooth hg) (symm_compact hc) (symm_even g)
  · simp_rw [phase_derivative]
    exact angular_integrable ((lift_compact hc).toSchwartzMap (lift_smooth hg))

theorem local_stable (D D' : Packet → ℕ) (g : ℝ → ℝ) :
    localTrace D g = localTrace D' g := by
  simp only [localTrace, return_eq]

/-- Traces on all surviving layers sum unconditionally to the local
distribution. Tests may distinguish the two time orientations. -/
theorem trace_formula (D : Packet → ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasSum (block (lift_smooth hg).continuous (lift_compact hc)) (localTrace D g) := by
  have h := trace_sum (lift_smooth hg) (lift_compact hc)
  have he := trace_sum (lift_smooth (symm_smooth hg)) (lift_compact (symm_compact hc))
  rw [explicit_formula (symm_smooth hg) (symm_compact hc) (symm_even g),
    symm_arch hg hc, symm_poles hg.continuous hc] at he
  have hf := (h.add ((flip.hasSum_iff).mpr h)).div_const 2
  rw [add_self_div_two] at hf
  rw [funext (symm_block hg hc)] at he
  rw [localTrace, (local_parts D hg hc).1.tsum_eq, phaseTerm_eq, boundary_eq,
    he.unique hf]
  exact h

/-- Simultaneously grow the finite spectral and prime sums. At each
step every prime repetition may change its residue depth independently. -/
theorem joint_limit (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {ι : Type*} {l : Filter ι} {S : ι → Finset Point} {R : ι → Finset Packet}
    (hS : Tendsto S l atTop) (hR : Tendsto R l atTop) (D : ι → Packet → ℕ) :
    Tendsto (fun i => (∑ p ∈ S i, block (lift_smooth hg).continuous (lift_compact hc) p) -
      (∑ r ∈ R i, (returnTerm (D i) g r : ℂ))) l
      (𝓝 (phaseTerm (liftTest g) + boundary (liftTest g))) := by
  let d : Packet → ℕ := fun _ => 0
  have h := trace_formula d hg hc
  have hp := (local_parts d hg hc).1
  rw [localTrace, hp.tsum_eq] at h
  have he := (h.comp hS).sub (hp.comp hR)
  rw [add_assoc, add_sub_cancel_left] at he
  simpa only [Function.comp_def, return_eq] using he

def remainder (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :=
  (∑' p, block (lift_smooth hg).continuous (lift_compact hc) p) -
    phaseTerm (liftTest g) - boundary (liftTest g)

theorem trace_windows (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (he : Function.Even g) :
    let S := Ioi 0 ∩ Function.support g
    (S ⊆ Iio (Real.log 2) → remainder hg hc = 0) ∧
    (S ⊆ Ioo 0 (Real.log 3) → remainder hg hc = ↑(-Real.sqrt 2 * Real.log 2 * g (Real.log 2))) ∧
    (S ⊆ Ioo (Real.log 3) (Real.log 5) → remainder hg hc = ↑(-Real.log 2 * g (Real.log 4))) ∧
    (S ⊆ Ioo (Real.log 5) (Real.log 7) → remainder hg hc = 0) := by
  rw [remainder, (trace_sum (lift_smooth hg) (lift_compact hc)).tsum_eq,
    phaseTerm_eq, boundary_eq]
  exact spectral_windows hg hc he

end
end Curvy.Geometry
