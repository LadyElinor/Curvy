module

public import Curvy.Cubic.HeckeCompletion

/-! # Transfer of multiplicities from exterior identities for pole-cleared symbols -/

@[expose] public section
namespace Curvy.CubicField
open Geometry Descent Complex Set Filter Topology
noncomputable section

private theorem depth_cast (A : EntireLayers) (w : ℂ) :
    analyticOrderAt A.u.val w = A.depth w := by
  have ha : AnalyticOnNhd ℂ A.u.val univ := fun z _ => (diff A.u).analyticAt z
  have hn : analyticOrderAt A.u.val w ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (x := A.base) (mem_univ _) (mem_univ _)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr A.nonzero)]
    simp
  exact (ENat.natCast_toNat hn).symm

private theorem extend_right (a b : E) (h : ∀ s : ℂ, 1 < s.re → a.val s = b.val s) :
    a.val = b.val := by
  have ha : AnalyticOnNhd ℂ a.val univ := fun z _ => (diff a).analyticAt z
  have hb : AnalyticOnNhd ℂ b.val univ := fun z _ => (diff b).analyticAt z
  apply ha.eq_of_eventuallyEq hb (z₀ := (2 : ℂ))
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
  exact h s hs

/-- Q, K and M represent entire symbols after clearing the same simple poles.
B is the entire quadratic factor. Only exterior identities are supplied. -/
structure ExteriorComparison (D : Levels)
    (Q B K M : EntireLayers) : Prop where
  cubic : ∀ s : ℂ, 1 < s.re →
    K.u.val s = Q.u.val s * (heckeArch s * right D s)
  regular : ∀ s : ℂ, 1 < s.re →
    M.u.val s = Q.u.val s * B.u.val s * (heckeArch s * right D s) ^ 2

namespace ExteriorComparison
variable {C : HeckeCompletion} {D : Levels} {Q B K M : EntireLayers}
variable (h : ExteriorComparison D Q B K M)
include h

theorem refineLevels (D' : Levels) : ExteriorComparison D' Q B K M := by
  constructor
  · intro s hs
    rw [right_independent D' D, h.cubic s hs]
  · intro s hs
    rw [right_independent D' D, h.regular s hs]

theorem cubic_order (w : ℂ) : K.depth w = Q.depth w + C.layers.depth w := by
  have e : K.u.val = Q.u.val * C.u.val :=
    extend_right K.u (Q.u * C.u) fun s hs => by
      change K.u.val s = Q.u.val s * C.u.val s
      rw [C.right_agrees D hs, h.cubic s hs]
  have ho := depth_cast K w
  rw [e, analyticOrderAt_mul ((diff Q.u).analyticAt w) ((diff C.u).analyticAt w),
    depth_cast Q w, show analyticOrderAt C.u.val w = C.layers.depth w from depth_cast C.layers w] at ho
  exact_mod_cast ho.symm

theorem regular_order (w : ℂ) :
    M.depth w = Q.depth w + B.depth w + 2 * C.layers.depth w := by
  have e : M.u.val = (Q.u.val * B.u.val) * (C.u.val * C.u.val) :=
    extend_right M.u ((Q.u * B.u) * (C.u * C.u)) fun s hs => by
      change M.u.val s = Q.u.val s * B.u.val s * (C.u.val s * C.u.val s)
      rw [C.right_agrees D hs, h.regular s hs, sq]
  have ha := (diff Q.u).analyticAt w
  have hb := (diff B.u).analyticAt w
  have hc := (diff C.u).analyticAt w
  have ho := depth_cast M w
  rw [e, analyticOrderAt_mul (ha.mul hb) (hc.mul hc), analyticOrderAt_mul ha hb,
    analyticOrderAt_mul hc hc, depth_cast Q w, depth_cast B w,
    show analyticOrderAt C.u.val w = C.layers.depth w from depth_cast C.layers w] at ho
  rw [two_mul]
  exact_mod_cast ho.symm

/-- Eliminate the unknown factor before continuation. No completion of the
cubic Artin product, division or disjointness of zero sets is required. -/
theorem shared_order (w : ℂ) :
    M.depth w + Q.depth w = B.depth w + 2 * K.depth w := by
  have e : M.u.val * Q.u.val = B.u.val * (K.u.val * K.u.val) :=
    extend_right (M.u * Q.u) (B.u * (K.u * K.u)) fun s hs => by
      change M.u.val s * Q.u.val s = B.u.val s * (K.u.val s * K.u.val s)
      rw [h.regular s hs, h.cubic s hs]
      ring
  have hk := (diff K.u).analyticAt w
  have ho := congrArg (fun g : ℂ → ℂ => analyticOrderAt g w) e
  rw [analyticOrderAt_mul ((diff M.u).analyticAt w) ((diff Q.u).analyticAt w),
    analyticOrderAt_mul ((diff B.u).analyticAt w) (hk.mul hk), analyticOrderAt_mul hk hk,
    depth_cast M w, depth_cast Q w, depth_cast B w, depth_cast K w] at ho
  rw [two_mul]
  exact_mod_cast ho

theorem finite_comparison (P : Finset ℂ) (f : E) :
    (∑ w ∈ P, ((M.graded w (M.project f)).trace + (Q.graded w (Q.project f)).trace)) =
    ∑ w ∈ P, ((B.graded w (B.project f)).trace + 2 * (K.graded w (K.project f)).trace) := by
  apply Finset.sum_congr rfl
  intro w _
  simp only [EntireLayers.graded_trace]
  have he : (M.depth w : ℂ) + Q.depth w = B.depth w + 2 * (K.depth w : ℂ) := by
    exact_mod_cast h.shared_order w
  linear_combination f.val w * he

theorem graded_comparison (D' : Levels) (w : ℂ) (f : E) :
    (M.graded w (M.project f)).trace =
      (Q.graded w (Q.project f)).trace + (B.graded w (B.project f)).trace +
        2 * (C.action D' w (heckeDescend D' f)).trace := by
  rw [EntireLayers.graded_trace, EntireLayers.graded_trace, EntireLayers.graded_trace, C.trace]
  change (M.depth w : ℂ) * f.val w = (Q.depth w : ℂ) * f.val w +
    (B.depth w : ℂ) * f.val w + 2 * ((C.layers.depth w : ℂ) * f.val w)
  rw [h.regular_order (C := C)]
  push_cast
  ring

end ExteriorComparison
end
end Curvy.CubicField
