module

public import Curvy.IndependentPhaseCounts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FunProp

/-! # Scaling on the full product of p-adic digit spaces

The input measure is translation invariant and has mass one. Its
scaling on every set is forced by the finite index of the return
image. In particular no pointwise density assumption is needed.
-/

@[expose] public section
namespace Curvy.Transverse
open MeasureTheory Measure TopologicalSpace IndependentPhaseCounts
open scoped ENNReal
noncomputable section

section Compact
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- For a continuous injection, pulling Haar probability back multiplies
it by the mass of the image. -/
theorem comap_index (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (T : G →+ G) (hc : Continuous T) (hi : Function.Injective T) :
    μ.comap T = μ (Set.range T) • μ := by
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  let _ : IsAddLeftInvariant (μ.comap T) := by
    constructor
    intro a
    ext s hs
    rw [Measure.map_apply (show Measurable (fun x : G => a+x) from measurable_const.add measurable_id) hs, he.comap_apply, he.comap_apply]
    have eq : T '' ((fun x => a+x) ⁻¹' s) = (fun x => T a + x) ⁻¹' (T '' s) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨a+x,hx,map_add T _ _⟩
      · rintro ⟨x,hx,heq⟩
        change T x = T a + y at heq
        exact ⟨x-a, by change a + (x-a) ∈ s; rwa [add_sub_cancel],
          by rw [map_sub, heq, add_sub_cancel_left]⟩
    rw [eq, measure_preimage_add]
  let _ : IsFiniteMeasure (μ.comap T) :=
    ⟨by rw [he.comap_apply]; exact measure_lt_top _ _⟩
  have hμ := addHaarMeasure_unique μ (⊤ : PositiveCompacts G)
  rw [PositiveCompacts.coe_top, measure_univ, one_smul] at hμ
  have ht := addHaarMeasure_unique (μ.comap T) (⊤ : PositiveCompacts G)
  rw [PositiveCompacts.coe_top, he.comap_apply, Set.image_univ, ← hμ] at ht
  exact ht

end Compact

abbrev Grid (p r : ℕ) [Fact p.Prime] := Fin r → ℤ_[p]

variable (p r m : ℕ) [Fact p.Prime]

def dilation : Grid p r →+ Grid p r where
  toFun x i := (p : ℤ_[p])^m * x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem dilation_injective : Function.Injective (dilation p r m) := by
  intro x y h
  funext i
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_left_cancel₀ (pow_ne_zero m hp) (congrFun h i)

theorem dilation_continuous : Continuous (dilation p r m) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

def digits : Grid p r →+ Phase p r m where
  toFun := reduce r m
  map_zero' := by ext; simp [reduce]
  map_add' x y := by ext; simp [reduce]

theorem range_dilation :
    Set.range (dilation p r m) = ((digits p r m).ker : Set (Grid p r)) := by
  have hd (x : ℤ_[p]) : PadicInt.toZModPow m x = 0 ↔ (p : ℤ_[p])^m ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  ext x
  change (∃ y, dilation p r m y = x) ↔ digits p r m x = 0
  constructor
  · rintro ⟨y,rfl⟩
    funext i
    exact (hd _).mpr ⟨y i,rfl⟩
  · intro h
    have hv (i : Fin r) : ∃ y, x i = (p : ℤ_[p])^m * y := (hd _).mp (congrFun h i)
    choose y hy using hv
    exact ⟨y, funext fun i => (hy i).symm⟩

theorem image_index : (digits p r m).ker.index = p^(m*r) := by
  rw [← AddMonoidHom.comap_bot, AddSubgroup.index_comap_of_surjective ⊥
    (show Function.Surjective (digits p r m) from reduce_surjective r m),
    AddSubgroup.index_bot, Nat.card_eq_fintype_card, phase_card]

variable [MeasurableSpace (Grid p r)] [BorelSpace (Grid p r)]

theorem embedding : MeasurableEmbedding (dilation p r m) :=
  ((dilation_continuous p r m).isClosedEmbedding (dilation_injective p r m)).measurableEmbedding

/-- A Haar probability satisfying the hypotheses below exists for every grid. -/
def probability : Measure (Grid p r) :=
  addHaarMeasure (⊤ : PositiveCompacts (Grid p r))

instance : IsProbabilityMeasure (probability p r) where
  measure_univ := by
    simpa only [probability, PositiveCompacts.coe_top] using
      (addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (Grid p r))))

instance : IsAddHaarMeasure (probability p r) := by
  unfold probability
  infer_instance

variable (μ : Measure (Grid p r)) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]

theorem range_mass : μ (Set.range (dilation p r m)) = 1 / (p : ℝ≥0∞)^(m*r) := by
  have hm := (embedding p r m).measurableSet_range
  rw [range_dilation] at hm ⊢
  have h := (digits p r m).ker.index_mul_measure hm μ
  rw [image_index, Nat.cast_pow, measure_univ] at h
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (ENNReal.eq_div_iff (pow_ne_zero _ hp) (by finiteness)).mpr h

theorem comap_dilation : μ.comap (dilation p r m) = (1 / (p : ℝ≥0∞)^(m*r)) • μ := by
  rw [comap_index μ _ (dilation_continuous p r m) (dilation_injective p r m), range_mass]

theorem image_mass (s : Set (Grid p r)) :
    μ (dilation p r m '' s) = (1 / (p : ℝ≥0∞)^(m*r)) * μ s := by
  rw [← (embedding p r m).comap_apply, comap_dilation, smul_apply, smul_eq_mul]

end
end Curvy.Transverse
