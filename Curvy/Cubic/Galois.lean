module

public import Curvy.Cubic.Inertia
public import Mathlib.Data.Finite.Perm

/-! # The full Galois group and the order of inertia -/

@[expose] public section
namespace Curvy.CubicField
open Polynomial NumberField
noncomputable section

private theorem divides {K : Type*} [Field K] [NumberField K]
    (F : Frame K) {σ : Gal(K/ℚ)} {g : S₃} {m : ℕ}
    (h : ∃ b : S₃, b⁻¹ * F.action σ * b = g) (hg : orderOf g = m) :
    m ∣ Nat.card Gal(K/ℚ) := by
  obtain ⟨b,hb⟩ := h
  change F.inBasis b σ = g at hb
  rw [← hg, ← hb]
  exact (orderOf_map_dvd (F.inBasis b) σ).trans (orderOf_dvd_natCard σ)

/-- The two actual Frobenius classes force the image to have order six. -/
theorem full {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsSplittingField ℚ K poly] (F : Frame K) :
    Function.Bijective F.action := by
  obtain ⟨P⟩ := place_exists K 2
  obtain ⟨T⟩ := place_exists K 3
  have h₂ : 2 ∣ Nat.card Gal(K/ℚ) :=
    divides F (P.at_two F P.is_frob) (orderOf_eq_prime (by decide) (by decide))
  have h₃ : 3 ∣ Nat.card Gal(K/ℚ) :=
    divides F (T.at_three F T.is_frob) (orderOf_eq_prime (by decide) (by decide))
  have hs : Nat.card S₃ = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hu := Nat.card_le_card_of_injective F.action F.faithful
  have hl : 0 < Nat.card Gal(K/ℚ) := Nat.card_pos
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨F.faithful, ?_⟩
  change Nat.card Gal(K/ℚ) ≤ Nat.card S₃ at hu
  change Nat.card Gal(K/ℚ) = Nat.card S₃
  rw [hs] at hu ⊢
  omega

def galoisEquiv : Gal(L/ℚ) ≃* S₃ := MulEquiv.ofBijective roots.action (full roots)

theorem inertia_order (P : Place L 229) :
    Nat.card (P.Q.inertia Gal(L/ℚ)) = 2 := by
  obtain ⟨b,hb⟩ := P.adapted_exists roots
  let J := P.Q.inertia Gal(L/ℚ)
  let a : J → S₃ := fun τ => roots.inBasis b τ.val
  have ha : Function.Injective a := by
    intro x y h
    exact Subtype.ext (roots.faithful (mul_left_cancel (mul_right_cancel
      (show b⁻¹ * roots.action x.val * b = b⁻¹ * roots.action y.val * b from h))))
  have hc (x : J) : a x = 1 ∨ a x = swap :=
    P.stabilizer_class roots hb (Ideal.inertia_le_stabilizer P.Q x.property)
  let mark := fun x : J => decide (a x = 1)
  have hi : Function.Injective mark := by
    intro x y h
    apply ha
    have he : a x = 1 ↔ a y = 1 := by simpa [mark] using h
    rcases hc x with hx|hx
    · exact hx.trans (he.mp hx).symm
    rcases hc y with hy|hy
    · exact (he.mpr hy).trans hy.symm
    · exact hx.trans hy.symm
  have hu := Nat.card_le_card_of_injective mark hi
  have hl : 0 < Nat.card J := Nat.card_pos
  have hn : Nat.card J ≠ 1 := P.ramified roots
  have h₂ : Nat.card Bool = 2 := by simp
  change Nat.card J = 2
  omega

end
end Curvy.CubicField
