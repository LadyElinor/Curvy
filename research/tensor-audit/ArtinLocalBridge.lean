module
public import OAI.NumberTheory.Langlands.ArtinBasic
public import OAI.NumberTheory.Langlands.FinPlace.ContactTame
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite

/-! Local arithmetic interface for the discriminant-229 control.
The local field, character and place inputs are explicit; no Curvy import crosses
the two toolchains. -/

public noncomputable section

open OAI.NumberTheory.Langlands NumberField
open scoped BigOperators

namespace CurvyAudit

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Residue degree one makes every Frobenius lift an inertia element. -/
theorem frob_mem_inertia_of_residue_one (w : FinPlace K) (hf : w.inertiaDeg ℚ = 1) :
    w.arFrob ℚ ∈ w.inertia ℚ := by
  have h := Subgroup.eq_of_le_of_card_ge (w.inertia_le_decomp ℚ) (by
    rw [w.card_decomp ℚ, w.card_inertia ℚ, hf, mul_one])
  rw [h]
  exact w.arFrob_mem ℚ

/-- In this case the inertia average is independent of the Frobenius lift and
of the positive repetition. -/
theorem artinCoeff_inertia_average (χ : Gal(K/ℚ) → ℂ) (w : FinPlace K)
    (hf : w.inertiaDeg ℚ = 1) (j : ℕ) :
    artinCoeff χ w j = (∑ᶠ σ : w.inertia ℚ, χ σ.val) / Nat.card (w.inertia ℚ) := by
  classical
  let := Fintype.ofFinite (w.inertia ℚ)
  let u : w.inertia ℚ := ⟨w.arFrob ℚ ^ j, (w.inertia ℚ).pow_mem (frob_mem_inertia_of_residue_one w hf) j⟩
  rw [artinCoeff, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight u) (fun σ : w.inertia ℚ => χ σ.val)

/-- With two-element inertia, a specified nonidentity element is the only
other element. -/
theorem inertia_cases_of_two (w : FinPlace K) (he : w.ramIdx ℚ = 2)
    {τ : w.inertia ℚ} (hne : τ ≠ 1) (g : w.inertia ℚ) : g = 1 ∨ g = τ := by
  have hc : Nat.card (w.inertia ℚ) = 2 := (w.card_inertia ℚ).trans he
  obtain ⟨a, ha, hu⟩ := (Nat.card_eq_two_iff' (1 : w.inertia ℚ)).mp hc
  by_cases hg : g = 1
  · exact Or.inl hg
  · exact Or.inr ((hu g hg).trans (hu τ hne).symm)

/-- The standard-character values (2,0) on inertia give return coefficient 1
for every repetition when the residue degree is one. -/
theorem artinCoeff_two_standard (χ : Gal(K/ℚ) → ℂ) (w : FinPlace K)
    (he : w.ramIdx ℚ = 2) (hf : w.inertiaDeg ℚ = 1)
    (τ : w.inertia ℚ) (hne : τ ≠ 1) (h1 : χ 1 = 2) (hτ : χ τ.val = 0)
    (j : ℕ) :
    artinCoeff χ w j = 1 := by
  classical
  let := Fintype.ofFinite (w.inertia ℚ)
  rw [artinCoeff_inertia_average χ w hf, finsum_eq_sum_of_fintype, w.card_inertia ℚ, he]
  have hu : (Finset.univ : Finset (w.inertia ℚ)) = {1, τ} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact inertia_cases_of_two w he hne g
  rw [hu, Finset.sum_pair (Ne.symm hne)]
  change (χ 1 + χ τ.val) / (2 : ℂ) = 1
  norm_num [h1, hτ]

/-- The tame contact contribution is log(p) for this two-element inertia
with standard-character values, at odd residue characteristic. -/
theorem artinCharge_two_standard (χ : Gal(K/ℚ) → ℂ) (w : FinPlace K)
    (he : w.ramIdx ℚ = 2) (odd : ¬ w.p.val ∣ 2)
    (τ : w.inertia ℚ) (hne : τ ≠ 1) (h1 : χ 1 = 2) (hτ : χ τ.val = 0) :
    artinCharge χ w = (logPrime w.p : ℂ) := by
  classical
  have hne' : τ.val ≠ 1 := fun e => hne (Subtype.ext e)
  have hc := w.contact_tame τ.val τ.property hne' (H := w.inertia ℚ)
    (by rw [w.card_inertia ℚ, he]; exact odd) τ.property
  rw [← w.ramIdx_rat, he] at hc
  rw [artinCharge, Finset.sum_eq_single τ.val]
  · rw [hc, h1, hτ]
    push_cast
    ring
  · intro g _ hg
    by_cases hm : g ∈ w.inertia ℚ
    · rcases inertia_cases_of_two w he hne ⟨g, hm⟩ with e|e
      · have e' : g = 1 := congrArg Subtype.val e
        simp [e']
      · exact (hg (congrArg Subtype.val e)).elim
    · rw [w.contact_eq_zero hm, Complex.ofReal_zero, zero_mul]
  · simp

/-- If the chosen places are unramified away from q and the q-contact is
log(q), the Artin data have log-conductor log(q). -/
theorem logQ_single_ramified {χ : Gal(K/ℚ) → ℂ} {D : ExplicitData}
    (hd : IsArtinExplicit χ D) (q : Nat.Primes)
    (w : Nat.Primes → FinPlace K) (hw : ∀ p, (w p).p = p)
    (hu : ∀ p, p ≠ q → (w p).ramIdx ℚ = 1)
    (hq : artinCharge χ (w q) = (logPrime q : ℂ)) :
    D.logQ = logPrime q := by
  have hs := hd.logQ w hw
  apply Complex.ofReal_injective
  rw [← hs.tsum_eq, tsum_eq_single q, hq]
  intro p hp
  exact artinCharge_unramified χ (hu p hp)

end CurvyAudit
