module

public import Curvy.Twisted.Complex
public import Curvy.FiniteContour

/-! # A finite cohomological trace over a closed rectangle -/

@[expose] public section
namespace Curvy.Twisted
open Geometry Descent Contour Complex DirichletCharacter Set Filter Topology
open scoped Real
noncomputable section

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
variable (D : Levels) (hχ : χ ≠ 1) (hp : χ.IsPrimitive)

def clear (χ : DirichletCharacter ℂ N) (R : ℝ) : Prop :=
  ∀ z, completedLFunction χ z = 0 → |z.im| ≠ R

include hχ in
theorem finite (R : ℝ) :
    {z | completedLFunction χ z = 0 ∧ |z.im| ≤ R ∧ 0 < z.re ∧ z.re < 1}.Finite := by
  have ha : AnalyticOnNhd ℂ (completedLFunction χ) univ :=
    fun z _ => (differentiable_completedLFunction hχ).analyticAt z
  have hd : {z | completedLFunction χ z = 0}ᶜ ∈ codiscrete ℂ :=
    ha.preimage_zero_mem_codiscreteWithin (x := 2) (layers hχ).nonzero (mem_univ _)
      isConnected_univ
  have hk : IsCompact (reProdIm (Icc (0 : ℝ) 1) (Icc (-R) R)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : IsClosed {z | completedLFunction χ z = 0} :=
    isClosed_eq (differentiable_completedLFunction hχ).continuous continuous_const
  have hi : IsDiscrete {z | completedLFunction χ z = 0} := by
    simpa using (mem_codiscrete'.mp hd).2
  refine ((hk.inter_right hc).finite (hi.mono inter_subset_right)).subset ?_
  rintro z ⟨hz,ht,ha,hb⟩
  exact ⟨mem_reProdIm.mpr ⟨⟨ha.le,hb.le⟩,abs_le.mp ht⟩,hz⟩

def points (hχ : χ ≠ 1) (R : ℝ) := (finite hχ R).toFinset

include hp in
theorem mem_points {R : ℝ} {z : ℂ} :
    z ∈ points hχ R ↔ completedLFunction χ z = 0 ∧ |z.im| ≤ R := by
  rw [points, Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,strip hχ hp h.1⟩⟩

include hχ hp in
/-- The heights with a clear contour meet every open interval. -/
theorem clear_between {a b : ℝ} (hab : a < b) : ∃ R ∈ Ioo a b, clear χ R := by
  obtain ⟨R,hR,hout⟩ := (Ioo_infinite hab).exists_notMem_finite
    ((points hχ b).finite_toSet.image (fun z => |z.im|))
  refine ⟨R,hR,fun z hz he => hout ⟨z,?_,he⟩⟩
  exact (mem_points hχ hp).mpr ⟨hz,he.le.trans hR.2.le⟩

def window (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (R : ℝ) (x : H D χ) :=
  ∑ z ∈ points hχ R, (action D hχ hp z x).trace

theorem finite_trace {R : ℝ} (hr : 0 < R) (hc : clear χ R) (f : E) :
    boundary (fun z => logDeriv (completedLFunction χ) z * f.val z) (-1/2) (3/2) R =
      2 * π * I * window D hχ hp R (descend D χ f) := by
  have ha : AnalyticOnNhd ℂ (completedLFunction χ) univ :=
    fun z _ => (differentiable_completedLFunction hχ).analyticAt z
  refine residues hr (points hχ R) id Function.injective_id
    (fun z => (action D hχ hp z (descend D χ f)).trace) ?_ ?_ ?_
  · intro z hz
    obtain ⟨he,ht⟩ := (mem_points hχ hp).mp hz
    obtain ⟨hl,hu⟩ := strip hχ hp he
    exact ⟨by simp; linarith, by simp; linarith, ht.lt_of_ne (hc z he)⟩
  · intro z _
    rw [trace]
    apply principal_weight _ ((diff f).analyticAt z)
    apply log_principal (ha z (mem_univ z))
    apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (x := 2) (mem_univ _) (mem_univ _)
    rw [analyticOrderAt_eq_zero.mpr (.inr (show completedLFunction χ 2 ≠ 0 from
      (layers hχ).nonzero))]
    simp
  · intro z hz hn
    have he : completedLFunction χ z ≠ 0 :=
      fun e => hn z ((mem_points hχ hp).mpr ⟨e,hz.2.2⟩) rfl
    have ht := ha z (mem_univ z)
    exact (ht.deriv.differentiableAt.div ht.differentiableAt he).mul (diff f z)

end
end Curvy.Twisted
