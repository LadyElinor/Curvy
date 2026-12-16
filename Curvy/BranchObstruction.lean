module

public import Curvy.BranchSupport

/-! # A bilateral shift in the kernel of central restriction

At label h, take shell h+z when its index is nonnegative. Each row needs
at most one shell, yet no uniform cutoff exists. The translates remain
independent after quotienting by all forward-transient vectors.
-/

@[expose] public section

namespace Curvy.BranchSupport

open ReversibleQuotient

/-- The diagonal has one occupied shell per row, unless the index is negative. -/
def diagonal (z : ℤ) : Sections ℕ :=
  (0, ⟨fun h j => if (j : ℤ) = (h : ℤ) + z then 1 else 0, by
    intro h
    refine ⟨h + z.natAbs + 1, fun j hj => ite_eq_right ?_⟩
    omega⟩)

abbrev Stable (I : Type*) := Sections I ⧸ transient (forward I)

def shifted (z : ℤ) : Stable ℕ := (transient (forward ℕ)).mkQ (diagonal z)

theorem shifted_restrict (z : ℤ) : restriction ℕ (shifted z) = 0 := rfl

/-- An individual shell test can be read off by a rational linear functional. -/
def coordinate {I : Type*} (h : I) (j : ℕ) : Sections I →ₗ[ℚ] ℚ where
  toFun x := x.2.val h j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_forward (z : ℤ) : forward ℕ (diagonal z) = diagonal (z-1) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  funext h j
  change (if ((j+1 : ℕ) : ℤ) = (h : ℤ) + z then (1 : ℚ) else 0) =
    if (j : ℤ) = (h : ℤ) + (z-1) then 1 else 0
  simp only [show (((j+1 : ℕ) : ℤ) = (h : ℤ) + z) ↔ (j : ℤ) = (h : ℤ) + (z-1) by omega]

theorem shift_forward (z : ℤ) : action ℕ (shifted z) = shifted (z-1) := by
  unfold action shifted
  rw [reversible_forward, diagonal_forward]

theorem shift_reverse (z : ℤ) : (action ℕ).symm (shifted z) = shifted (z+1) := by
  apply (action ℕ).injective
  rw [LinearEquiv.apply_symm_apply, shift_forward, add_sub_cancel_right]

/-- A common cutoff on a finite combination forces every scalar to be zero.
The detecting row may depend on both the cutoff and the tested translate. -/
theorem shifted_independent : LinearIndependent ℚ shifted := by
  apply linearIndependent_iff'.2
  intro s a heq i hi
  have hz : (transient (forward ℕ)).mkQ (∑ k ∈ s, a k • diagonal k) = 0 := by
    rw [map_sum]
    simpa only [map_smul, shifted] using heq
  obtain ⟨N, hN⟩ := ((transient_iff _).mp
    ((Submodule.Quotient.mk_eq_zero (transient (forward ℕ))).mp hz)).2
  let h := N + i.natAbs
  let j := ((h : ℤ) + i).toNat
  have hj : N ≤ j := by
    dsimp [h, j]
    omega
  have hjk (k : ℤ) : (j : ℤ) = h + k ↔ k = i := by
    dsimp [h, j]
    omega
  have test (k : ℤ) : coordinate h j (diagonal k) = if k = i then 1 else 0 := by
    change (if (j : ℤ) = (h : ℤ) + k then (1 : ℚ) else 0) = _
    simp only [hjk]
  have hv : coordinate h j (∑ k ∈ s, a k • diagonal k) = 0 := hN h j hj
  simpa [map_sum, test, mul_ite, hi] using hv

/-- Central restriction loses information even after the returns become reversible. -/
theorem restriction_not_injective : ¬ Function.Injective (restriction ℕ) := by
  intro hi
  exact shifted_independent.ne_zero 0 (hi ((shifted_restrict 0).trans (map_zero _).symm))

end Curvy.BranchSupport
