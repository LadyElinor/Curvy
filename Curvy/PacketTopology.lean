module

public import Curvy.CongruenceTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.LinearAlgebra.Trace

/-! # Topology and ordinary coefficients of a suspended residual packet

A primitive representative can prescribe any finite residual test by a
single congruence. The time relation then permits the same point to meet
every nonempty open subset of the packet.
-/

@[expose] public section

namespace Curvy.PacketTopology

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The domain time is the logarithm of the positive scaling coordinate.
The hypotheses express the primitive presentation, finite evaluation
topology and dyadic suspension relation. -/
theorem packet_indiscrete (π : C(X × ℝ, Y)) (D : ℕ → X → X) (primitive : Set X)
    (represent : ∀ y, ∃ x ∈ primitive, ∃ t, π (x,t) = y)
    (tests : ∀ x ∈ primitive, ∀ (b : X) (V : Set X), V ∈ 𝓝 b → ∃ d : ℕ, ∃ _ : Odd d,
      ∃ r : ZMod d, ∀ n : ℕ, 0 < n → Odd n → (n : ZMod d) = r → D n x ∈ V)
    (same : ∀ x ∈ primitive, ∀ (s : ℝ) (n k : ℕ), 0 < n → Odd n →
      π (D n x, s - Real.log ((n : ℝ)/2^k)) = π (x,s)) :
    IndiscreteTopology Y := by
  refine ⟨TopologicalSpace.ext (funext fun U => propext ?_)⟩
  rw [TopologicalSpace.isOpen_top_iff]
  refine ⟨fun hU => ?_, ?_⟩
  · rcases U.eq_empty_or_nonempty with hu | ⟨v,hv⟩
    · exact Or.inl hu
    right
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b, _, t, rfl⟩ := represent v
    obtain ⟨x, hx, s, rfl⟩ := represent y
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp
      ((hU.preimage π.continuous).mem_nhds (show (b,t) ∈ π ⁻¹' U from hv))
    obtain ⟨d,hd,r,hr⟩ := tests x hx b V hV
    let c := Real.exp (s-t)
    have hc : 0 < c := Real.exp_pos _
    have hh : ContinuousAt (fun z : ℝ => s - Real.log z) c :=
      continuousAt_const.sub (Real.continuousAt_log hc.ne')
    have he : s - Real.log c = t := by simp [c]
    have ht : (fun z : ℝ => s - Real.log z) ⁻¹' W ∈ 𝓝 c :=
      hh (by simpa only [he] using hW)
    obtain ⟨a, e, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem ht (isOpen_Ioi.mem_nhds hc))
    obtain ⟨k,n,hn,ho,hnr,hlo,hhi⟩ :=
      (CongruenceTime.odd_residue_in_interval hd r (le_max_right a 0)
        ((max_lt hab.1 hc).trans hab.2)).exists
    have hw := (hsub ⟨(le_max_left _ _).trans_lt hlo,hhi⟩).1
    rw [← same x hx s n k hn ho]
    exact hVW ⟨hr n hn ho hnr,hw⟩
  · rintro (rfl | rfl)
    exacts [isOpen_empty,isOpen_univ]

/-- Evaluation at one point identifies all ordinary locally constant coefficients. -/
noncomputable def scalarEquiv [IndiscreteTopology Y] (y : Y) :
    LocallyConstant Y ℚ ≃ₗ[ℚ] ℚ where
  toFun f := f y
  invFun := LocallyConstant.const Y
  left_inv f := (f.eq_const y).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every time map gives the very same ordinary degree-zero trace. -/
theorem ordinary_trace [IndiscreteTopology Y] (y : Y) (flow : C(Y,Y)) :
    LinearMap.trace ℚ _ (LocallyConstant.comapₗ ℚ flow (Z := ℚ)) = 1 := by
  let e := scalarEquiv y
  have : Module.Finite ℚ (LocallyConstant Y ℚ) := Module.Finite.equiv e.symm
  have he : LocallyConstant.comapₗ ℚ flow (Z := ℚ) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    rw [f.eq_const y]
    rfl
  rw [he, LinearMap.trace_id, e.finrank_eq, Module.finrank_self, Nat.cast_one]

end Curvy.PacketTopology
