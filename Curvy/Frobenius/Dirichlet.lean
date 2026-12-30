module

public import Curvy.Frobenius.Packet

/-! # Arithmetic Frobenius on residue classes

For the cyclotomic example use the unit p modulo N. At primes dividing
the modulus omit the Euler factor, as in the L-series of the given
Dirichlet character, including when the character is imprimitive.
-/

@[expose] public section
namespace Curvy.Frobenius
open ArithmeticFunction PacketPrimeTrace
open scoped LSeries.notation
noncomputable section

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

open Classical in
def residue (N : ℕ) (p : Nat.Primes) : Option (ZMod N)ˣ :=
  if h : IsUnit (p.val : ZMod N) then some h.unit else none

def cyclotomic : Circle (ZMod N)ˣ (Fin 1) where
  rep := {
    toFun := fun g => Matrix.scalar (Fin 1) (χ (g : ZMod N))
    map_one' := by rw [Units.val_one, map_one, map_one]
    map_mul' := by intros; rw [Units.val_mul, map_mul, map_mul] }
  frob := residue N

theorem cyclotomic_dual : (cyclotomic χ).dual = cyclotomic χ⁻¹ := by
  unfold Circle.dual cyclotomic
  congr 1
  ext g : 1
  change (Matrix.scalar (Fin 1) (χ (↑g⁻¹ : ZMod N))).transpose =
    Matrix.scalar (Fin 1) (χ⁻¹ (g : ZMod N))
  rw [MulChar.inv_apply, Ring.inverse_unit]
  simp

theorem cyclotomic_matrix (p : Nat.Primes) :
    (cyclotomic χ).localMatrix p = Matrix.scalar (Fin 1) (χ p.val) := by
  classical
  by_cases h : IsUnit (p.val : ZMod N)
  · simp [Circle.localMatrix, cyclotomic, residue, h]
  · rw [χ.map_nonunit h, _root_.map_zero]
    simp [Circle.localMatrix, cyclotomic, residue, h]

theorem cyclotomic_character (r : Nat.Primes × ℕ) :
    (cyclotomic χ).character r = χ (primePower r) := by
  rw [Circle.character, cyclotomic_matrix, ← map_pow, primePower, Nat.cast_pow, map_pow χ]
  simp

/-- Agreement at all integers includes vanishing off the prime powers. -/
theorem cyclotomic_coefficient :
    weightedCoefficient (cyclotomic χ).character = ↗χ * ↗vonMangoldt := by
  funext n
  by_cases hn : n ∈ Set.range primePower
  · obtain ⟨r, rfl⟩ := hn
    rw [weightedCoefficient, primePower_injective.extend_apply, cyclotomic_character]
    rfl
  · have hΛ : vonMangoldt n = 0 :=
      not_ne_iff.mp (mt vonMangoldt_ne_zero_iff.mp (fun h => hn (primePower_range.mpr h)))
    simp [weightedCoefficient, hΛ]

/-- The forward trace for this arithmetic family is a genuine logarithmic derivative. -/
theorem cyclotomic_packet {s : ℂ} (hs : 1 < s.re) :
    HasSum ((cyclotomic χ).packet s) (-deriv (LSeries ↗χ) s / LSeries ↗χ s) := by
  apply (weighted_hasSum_iff _ _ _).mpr
  rw [cyclotomic_coefficient, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).LSeriesHasSum

end
end Curvy.Frobenius
