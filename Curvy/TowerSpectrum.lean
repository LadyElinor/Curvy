module

public import Curvy.IndependentTowerTrace
public import Curvy.ReturnRigidity

/-! # The nonzero modes of the normalized inverse tower traces

The input is the computed trace of the finite matrices at a fixed depth.
No infinite-product trace or identification with a zeta spectrum is used.
-/

@[expose] public section
namespace Curvy.IndependentTowerTrace
noncomputable section

open Finset SpectralSupport

/-- One inverse return for `r` independent normalized coordinates. -/
def inverseBase (r : ℕ) : ℂ := ((2 : ℂ)⁻¹) ^ r

theorem inverseBase_ne_zero (r : ℕ) : inverseBase r ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (by norm_num))

/-- The power law follows from the matrix calculation for every depth. -/
theorem inverse_power (r n m : ℕ) (hm : 0 < m) :
    ((inverseCompression r n m).trace : ℂ) = inverseBase r ^ m := by
  rw [(signed_traces r n m hm).2]
  simp only [inverseBase, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat,
    ← inv_pow, ← pow_mul, Nat.mul_comm m r]

variable {ι : Type*} {I : Finset ι} {x w : ι → ℂ}

/-- Test the candidate at its distinct nonzero bases plus the known
tower base. Coincidence with an existing base costs no extra sample. -/
def comparisonBases (r : ℕ) (I : Finset ι) (x : ι → ℂ) : Finset ℂ :=
  insert (inverseBase r) ((I.image x).erase 0)

/-- Agreement on this finite window determines the net coefficient at
*every* nonzero complex number, including bases absent from the candidate. -/
theorem inverse_rigidity (r n : ℕ)
    (h : ∀ m : ℕ, 0 < m → m ≤ (comparisonBases r I x).card →
      (∑ i ∈ I, w i * x i ^ m) = ((inverseCompression r n m).trace : ℂ))
    (a : ℂ) (ha : a ≠ 0) :
    grouped I x w a = if a = inverseBase r then 1 else 0 := by
  have cover : ∀ i ∈ I, x i ≠ 0 → x i ∈ comparisonBases r I x :=
    fun i hi h0 => mem_insert_of_mem (mem_erase.mpr ⟨h0, mem_image_of_mem x hi⟩)
  have hb : inverseBase r ∈ comparisonBases r I x := mem_insert_self _ _
  by_cases hs : a ∈ comparisonBases r I x
  · let d : ℂ → ℂ := fun z => if z = inverseBase r then 1 else 0
    change grouped I x w a = d a
    apply return_rigidity _ hs ha
    intro m hm hcard
    rw [moment_grouped cover w hm, h m hm hcard, inverse_power r n m hm]
    simp [moment, d, ite_mul, hb]
  · have hne : a ≠ inverseBase r := by rintro rfl; exact hs hb
    rw [ite_eq_right hne, grouped]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hiI, rfl⟩ := mem_filter.mp hi
    exact (hs (cover i hiI ha)).elim

/-- In particular the base must actually occur. Signed extra modes
can cancel, so this is not a raw dimension statement. -/
theorem inverse_base_present (r n : ℕ)
    (h : ∀ m : ℕ, 0 < m → m ≤ (comparisonBases r I x).card →
      (∑ i ∈ I, w i * x i ^ m) = ((inverseCompression r n m).trace : ℂ)) :
    ∃ i ∈ I, x i = inverseBase r := by
  have he := inverse_rigidity r n h _ (inverseBase_ne_zero r)
  rw [ite_eq_left rfl, grouped] at he
  by_contra! hn
  have hz : (I.filter fun i => x i = inverseBase r) = ∅ :=
    filter_eq_empty_iff.mpr hn
  rw [hz, sum_empty] at he
  exact zero_ne_one he

/-- For an unweighted power trace, the nonzero part has multiplicity
one at the forced base and zero everywhere else. -/
theorem inverse_multiplicity (r n : ℕ)
    (h : ∀ m : ℕ, 0 < m → m ≤ (comparisonBases r I x).card →
      (∑ i ∈ I, x i ^ m) = ((inverseCompression r n m).trace : ℂ))
    (a : ℂ) (ha : a ≠ 0) :
    (I.filter fun i => x i = a).card = if a = inverseBase r then 1 else 0 := by
  have he := inverse_rigidity (w := fun _ => 1) r n (by simpa using h) a ha
  split <;> rename_i heq <;> simpa [grouped, heq] using he

end
end Curvy.IndependentTowerTrace
