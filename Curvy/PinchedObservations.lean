module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Algebra.Support

/-! # A deformation of a projected observation space

The base observation can vanish only when the second observation vanishes.
Contraction of the second observation fixes the base at all times.
This is a statement about the projected model with its subspace topology.
-/

@[expose] public section

namespace Curvy.PinchedObservations

open scoped unitInterval

/-- The vertical fiber over zero is a singleton. -/
abbrev Model (B V : Type*) [Zero B] [Zero V] :=
  {x : B × V // x.1 = 0 → x.2 = 0}

variable {B V : Type*} [Zero B] [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Projection onto the zero section, regarded as a self-map. -/
def retract : C(Model B V, Model B V) where
  toFun x := ⟨(x.val.1, 0), fun _ ↦ rfl⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
    |>.subtype_mk _

/-- Contract the vertical observation linearly. The entire zero section stays fixed. -/
noncomputable def verticalHomotopy :
    (ContinuousMap.id (Model B V)).HomotopyRel retract {x | x.val.2 = 0} where
  toFun p := ⟨(p.2.val.1, (1 - (p.1 : ℝ)) • p.2.val.2), fun hb ↦ by rw [p.2.property hb, smul_zero]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  map_zero_left x := Subtype.ext (Prod.ext rfl (by simp))
  map_one_left x := Subtype.ext (Prod.ext rfl (by simp [retract]))
  prop' t x hx := by
    apply Subtype.ext
    change (x.val.1, (1 - (t : ℝ)) • x.val.2) = x.val
    rw [show x.val.2 = 0 from hx, smul_zero]
    exact Prod.ext rfl (show 0 = x.val.2 from hx.symm)

theorem verticalHomotopy_base (t : I) (x : Model B V) :
    (verticalHomotopy (t, x)).val.1 = x.val.1 := rfl

/-- A return may change the base while multiplying the second observation by a scalar.
The base map reflects zero, as does every invertible dyadic multiplier. -/
def returnMap (f : B → B) (hf : ∀ b, f b = 0 → b = 0) (a : ℝ) (x : Model B V) :
    Model B V :=
  ⟨(f x.val.1, a • x.val.2), fun hb ↦ by rw [x.property (hf _ hb), smul_zero]⟩

theorem verticalHomotopy_commutes (t : I) (f : B → B) (hf : ∀ b, f b = 0 → b = 0)
    (a : ℝ) (x : Model B V) :
    verticalHomotopy (t, returnMap f hf a x) = returnMap f hf a (verticalHomotopy (t, x)) :=
  Subtype.ext (Prod.ext rfl (smul_comm (1 - (t : ℝ)) a x.val.2))

section CompactNeighborhoods

open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {F : X → Y} {x : X}

/-- If observations in every neighborhood approach a value never attained in the
whole space, no neighborhood of the point is compact. The missing value can vary. -/
theorem not_isCompact_of_missing_limits (hF : Continuous F)
    (h : ∀ U ∈ 𝓝 x, ∃ y ∉ Set.range F, y ∈ closure (F '' U)) {K : Set X}
    (hK : K ∈ 𝓝 x) : ¬IsCompact K := by
  intro hcompact
  obtain ⟨y, hy, hcl⟩ := h K hK
  rw [(hcompact.image hF).isClosed.closure_eq] at hcl
  exact hy (Set.image_subset_range F K hcl)

/-- A nonzero value of a continuous function of compact support would give a
compact neighborhood of the point. -/
theorem compactlySupported_eq_zero_of_no_compact_nhds
    (h : ∀ K ∈ 𝓝 x, ¬IsCompact K) {g : X → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : g x = 0 := by
  by_contra hne
  have hU : Function.support g ∈ 𝓝 x := hg.isOpen_support.mem_nhds hne
  exact h _ (Filter.mem_of_superset hU (subset_tsupport g)) hc.isCompact

/-- Continuous spatial cutoffs of compact support vanish at a missing-limit point. -/
theorem compactlySupported_eq_zero_of_missing_limits (hF : Continuous F)
    (h : ∀ U ∈ 𝓝 x, ∃ y ∉ Set.range F, y ∈ closure (F '' U))
    {g : X → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) : g x = 0 :=
  compactlySupported_eq_zero_of_no_compact_nhds
    (fun _ hK ↦ not_isCompact_of_missing_limits hF h hK) hg hc

/-- Compact neighborhoods bound every continuous real observation. The observable
witnessing unboundedness may be chosen anew for each neighborhood. -/
theorem not_isCompact_of_unbounded_observations
    (h : ∀ U ∈ 𝓝 x, ∃ g : C(X, ℝ), ¬BddAbove (g '' U)) {K : Set X}
    (hK : K ∈ 𝓝 x) : ¬IsCompact K := by
  intro hcompact
  obtain ⟨g, hg⟩ := h K hK
  exact hg (hcompact.image g.continuous).bddAbove

/-- If an observable is unbounded in every neighborhood of every point, every
continuous real-valued function of compact support is identically zero. -/
theorem compactlySupported_eq_zero_of_unbounded_observations
    (h : ∀ (p : X), ∀ U ∈ 𝓝 p, ∃ g : C(X, ℝ), ¬BddAbove (g '' U))
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : f = 0 := by
  funext p
  exact compactlySupported_eq_zero_of_no_compact_nhds
    (fun _ hK ↦ not_isCompact_of_unbounded_observations (h p) hK) hf hc

end CompactNeighborhoods

end Curvy.PinchedObservations
