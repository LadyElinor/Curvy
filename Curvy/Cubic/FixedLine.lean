module

public import Curvy.Cubic.Inertia
public import Curvy.Frobenius.RankTwo

/-! # Restrict the standard representation to inertia invariants -/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial Ideal Matrix Frobenius.RankTwo
noncomputable section

/-- Coordinates in the basis obtained after placing the colliding roots first. -/
def diagonalLine : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun u _ := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem line_injective : Function.Injective diagonalLine := by
  intro u v e
  funext i
  fin_cases i
  exact congrFun e 0

namespace Place
variable {K : Type*} [Field K] [NumberField K] (P : Place K 229) (F : Frame K)

def Fixed (b : S₃) (v : Fin 2 → ℂ) : Prop :=
  ∀ τ ∈ P.Q.inertia Gal(K/ℚ), standard (F.inBasis b τ) *ᵥ v = v

variable [IsGalois ℚ K] [IsSplittingField ℚ K poly] {b : S₃}

theorem fixed_iff_line (hb : P.Adapted F b) (v : Fin 2 → ℂ) :
    P.Fixed F b v ↔ v ∈ LinearMap.range diagonalLine := by
  constructor
  · intro h
    obtain ⟨τ,hτ,he⟩ := P.inertia_swap F hb
    have hv := h τ hτ
    rw [he, show swap = two from rfl, Frobenius.RankTwo.at_two] at hv
    have e : v 0 = v 1 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    refine ⟨fun _ => v 0, ?_⟩
    funext i
    change v 0 = v i
    fin_cases i
    · rfl
    · exact e
  · rintro ⟨u,rfl⟩ τ hτ
    rcases P.stabilizer_class F hb (Ideal.inertia_le_stabilizer _ hτ) with h|h
    · rw [h, map_one, one_mulVec]
    · rw [h, show swap = two from rfl, Frobenius.RankTwo.at_two]
      funext i
      fin_cases i <;> simp [diagonalLine, mulVec, dotProduct, Fin.sum_univ_two]

/-- In the displayed coordinate on the fixed line the induced operator is the
identity for every arithmetic Frobenius lift. -/
theorem restricted (hb : P.Adapted F b) {σ : Gal(K/ℚ)}
    (hσ : IsArithFrobAt ℤ σ P.Q) (u : Fin 1 → ℂ) :
    standard (F.inBasis b σ) *ᵥ diagonalLine u =
      diagonalLine ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ u) := by
  rw [one_mulVec]
  apply (P.fixed_iff_line F hb _).mpr ⟨u,rfl⟩ σ
  rw [← P.decomposition_eq_inertia F]
  exact hσ.mem_stabilizer

end Place
end
end Curvy.CubicField
