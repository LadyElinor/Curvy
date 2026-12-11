module

public import Curvy.KummerClasses
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite phase counts for independent radical coordinates

The coordinates here are an explicit product of residue digits. The orbit
classification assumes that every coordinate can be translated independently
by a multiple of the common cyclotomic digit. The arithmetic realization of
these translations by the radical towers of distinct odd primes is a separate
Kummer-theoretic argument; it is not an axiom of this module.
-/

@[expose] public section

namespace Curvy.IndependentPhaseCounts

/-- `r` independently retained phase digits at depth `n`. -/
abbrev Phase (p r n : ℕ) := Fin r → ZMod (p ^ n)

variable {p : ℕ} [Fact p.Prime]

/-- Simultaneous reduction of the independent p-adic coordinates. -/
noncomputable def reduce (r n : ℕ) (x : Fin r → ℤ_[p]) : Phase p r n :=
  fun i => PadicInt.toZModPow n (x i)

/-- Independent translations classify the joint orbit by its vector of residues.
The same unit and depth occur in every coordinate, including the cases r=0
and n=0. -/
theorem translate_iff_same_residues (r n : ℕ) (u : ℤ_[p]ˣ)
    (x y : Fin r → ℤ_[p]) :
    (∃ c : Fin r → ℤ_[p], ∀ i,
      y i = x i + ((p : ℤ_[p]) ^ n * (u : ℤ_[p])) * c i) ↔
      reduce r n x = reduce r n y := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    funext i
    exact (KummerClasses.translate_iff_same_residue n u (x i) (y i)).mp ⟨c i, hc i⟩
  · intro h
    have hi (i : Fin r) : ∃ c : ℤ_[p],
        y i = x i + ((p : ℤ_[p]) ^ n * (u : ℤ_[p])) * c :=
      (KummerClasses.translate_iff_same_residue n u (x i) (y i)).mpr (congrFun h i)
    choose c hc using hi
    exact ⟨c, hc⟩

/-- Every residue vector occurs, so the residue classification omits no orbit. -/
theorem reduce_surjective (r n : ℕ) : Function.Surjective (reduce (p := p) r n) := by
  intro x
  refine ⟨fun i => ((x i).val : ℤ_[p]), ?_⟩
  funext i
  simp [reduce]

/-- Exact number of phase classes for r independent coordinates. -/
theorem phase_card (r n : ℕ) : Fintype.card (Phase p r n) = p ^ (n * r) := by
  simp [Phase, ZMod.card, ← pow_mul]

/-- The m-th return multiplies every representative by pᵐ and raises depth by m. -/
def returnPhases (p r n m : ℕ) (x : Phase p r n) : Phase p r (n + m) :=
  fun i => KummerClasses.returnDigit p n m (x i)

/-- The finite vector return comes from simultaneous multiplication on ℤₚʳ. -/
theorem returnPhases_reduction (r n m : ℕ) (x : Fin r → ℤ_[p]) :
    returnPhases p r n m (reduce r n x) =
      reduce r (n + m) (fun i => (p : ℤ_[p]) ^ m * x i) := by
  funext i
  exact KummerClasses.returnDigit_reduction n m (x i)

/-- The map between successive observed phase spaces is injective. -/
theorem returnPhases_injective (r n m : ℕ) :
    Function.Injective (returnPhases p r n m) := by
  intro x y h
  funext i
  exact KummerClasses.returnDigit_injective n m (congrFun h i)

/-- The return occupies exactly as many finer classes as there were source classes. -/
theorem returnPhases_image_card (r n m : ℕ) :
    (Finset.univ.image (returnPhases p r n m)).card = p ^ (n * r) := by
  rw [Finset.card_image_of_injective _ (returnPhases_injective r n m),
    Finset.card_univ, phase_card]

/-- Uniform counting gives p⁻ᵐʳ. This is an image fraction, not an assertion
about an arithmetic trace or a spectral multiplicity. -/
theorem returnPhases_image_fraction (r n m : ℕ) :
    ((Finset.univ.image (returnPhases p r n m)).card : ℚ) /
      Fintype.card (Phase p r (n + m)) = 1 / (p : ℚ) ^ (m * r) := by
  rw [returnPhases_image_card, phase_card, Nat.cast_pow, Nat.cast_pow,
    Nat.add_mul, pow_add]
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

/-- At depth two, two dyadic coordinates have 16 classes; the next two
return targets have respectively 64 and 256 classes. -/
theorem two_towers_depth_two_counts :
    Fintype.card (Phase 2 2 2) = 16 ∧
    (Finset.univ.image (returnPhases 2 2 2 1)).card = 16 ∧
    Fintype.card (Phase 2 2 3) = 64 ∧
    (Finset.univ.image (returnPhases 2 2 2 2)).card = 16 ∧
    Fintype.card (Phase 2 2 4) = 256 := by
  norm_num [phase_card, returnPhases_image_card]

/-- The two-tower fractions in the first two returns. -/
theorem two_towers_depth_two_fractions :
    ((Finset.univ.image (returnPhases 2 2 2 1)).card : ℚ) /
      Fintype.card (Phase 2 2 3) = 1/4 ∧
    ((Finset.univ.image (returnPhases 2 2 2 2)).card : ℚ) /
      Fintype.card (Phase 2 2 4) = 1/16 := by
  norm_num [returnPhases_image_card, phase_card]

end Curvy.IndependentPhaseCounts
