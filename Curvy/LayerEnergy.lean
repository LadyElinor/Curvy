module

public import Curvy.TracePositivity

/-! # Energy of the actual surviving layers

Give each layer one complex coordinate. This construction uses no
simplicity hypothesis and makes no assertion about the radical of the
ungraded cohomology. -/

@[expose] public section
namespace Curvy.Geometry
open Complex Finset
noncomputable section

abbrev LayerVector := (p : Point) → Fin (depth p.val) → ℂ

def layerEnergy (N : ℕ) (v : LayerVector) : ℝ :=
  ∑ p ∈ heightWindow N, ∑ i, ‖v p i‖^2

def layerFlow (t : ℝ) (v : LayerVector) : LayerVector :=
  fun p => (graded p.val (flow t)).mulVec (v p)

theorem layerFlow_apply (t : ℝ) (v : LayerVector) (p : Point) (i : Fin (depth p.val)) :
    layerFlow t v p i = exp ((p.val - 1/2) * t) * v p i := by
  rw [layerFlow, flow, graded_project, Matrix.mulVec_diagonal]

theorem layer_nonneg (N : ℕ) (v : LayerVector) : 0 ≤ layerEnergy N v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem layer_zero (N : ℕ) (v : LayerVector) :
    layerEnergy N v = 0 ↔ ∀ p ∈ heightWindow N, v p = 0 := by
  simp only [layerEnergy, sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff, norm_eq_zero, mem_univ, forall_const, funext_iff, Pi.zero_apply]

theorem layer_initial (N : ℕ) : layerEnergy N 1 = windowMass N := by
  simp [layerEnergy, windowMass]

theorem layer_evolved (N : ℕ) : layerEnergy N (layerFlow 1 1) = windowEnergy N := by
  simp [layerEnergy, layerFlow_apply, windowEnergy, stepBase]

/-- In a fixed window a single test on all ones is equivalent to
isometry of the graded flow for every vector and every real time. -/
theorem layer_isometry_iff (N : ℕ) :
    (∀ v t, layerEnergy N (layerFlow t v) = layerEnergy N v) ↔
      windowEnergy N ≤ windowMass N := by
  constructor
  · intro h
    have he := h 1 1
    rw [layer_evolved, layer_initial] at he
    exact he.le
  · intro h v t
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro i _
    simp [layerFlow_apply, norm_exp, (energy_upper_iff N).mp h p hp]

theorem rh_iff_layer_isometry : RiemannHypothesis ↔
    ∀ N v t, layerEnergy N (layerFlow t v) = layerEnergy N v := by
  simp_rw [layer_isometry_iff]
  exact rh_iff_one_step

end
end Curvy.Geometry
