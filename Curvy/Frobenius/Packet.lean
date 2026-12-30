module

public import Curvy.PacketPrimeTrace
public import Curvy.PrimitivePacketTrace
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Prime circles with a finite group action

The group element at each included prime is supplied up to conjugacy.
An omitted local factor has zero positive returns. No choice of inertia
invariants or global Galois extension is implicit in these data.
-/

@[expose] public section
namespace Curvy.Frobenius
open PacketPrimeTrace Matrix
open scoped SchwartzMap
noncomputable section

structure Circle (G ι : Type*) [Group G] [Fintype ι] [DecidableEq ι] where
  rep : G →* Matrix ι ι ℂ
  frob : Nat.Primes → Option G

namespace Circle
variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- A zero matrix gives zero at every positive repetition of an omitted prime. -/
def localMatrix (S : Circle G ι) (p : Nat.Primes) : Matrix ι ι ℂ :=
  (S.frob p).elim 0 S.rep

/-- Curvy indexes the m-th positive return by k = m - 1. -/
def character (S : Circle G ι) (r : Nat.Primes × ℕ) : ℂ :=
  trace (S.localMatrix r.1 ^ (r.2 + 1))

variable (S : Circle G ι) (p : Nat.Primes) (k : ℕ)

theorem included {g : G} (h : S.frob p = some g) :
    S.character (p, k) = trace (S.rep (g ^ (k + 1))) := by
  simp [character, localMatrix, h, map_pow]

theorem omitted (h : S.frob p = none) : S.character (p, k) = 0 := by
  simp [character, localMatrix, h]

/-- Changing representatives independently at every prime preserves all returns. -/
def conjugate (a : Nat.Primes → G) : Circle G ι :=
  { S with frob := fun q => (S.frob q).map (fun g => a q * g * (a q)⁻¹) }

theorem conjugate_character (a : Nat.Primes → G) :
    (S.conjugate a).character (p, k) = S.character (p, k) := by
  cases h : S.frob p with
  | none => simp [character, localMatrix, conjugate, h]
  | some g =>
    change trace ((S.conjugate a).localMatrix p ^ (k+1)) =
      trace (S.localMatrix p ^ (k+1))
    simp only [localMatrix, conjugate, h, Option.map_some, Option.elim_some]
    rw [mul_assoc, map_mul, trace_mul_pow_comm, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Opposite orientation uses the contragredient representation. -/
def dual : Circle G ι where
  rep := {
    toFun := fun g => (S.rep g⁻¹).transpose
    map_one' := by simp
    map_mul' := by intros; rw [_root_.mul_inv_rev, map_mul, transpose_mul] }
  frob := S.frob

@[simp] theorem dual_dual : S.dual.dual = S := by
  unfold dual
  congr 1
  ext g : 1
  simp

theorem conjugate_dual (a : Nat.Primes → G) :
    (S.conjugate a).dual = S.dual.conjugate a := rfl

theorem dual_included {g : G} (h : S.frob p = some g) :
    S.dual.character (p, k) = trace (S.rep ((g⁻¹) ^ (k + 1))) := by
  rw [S.dual.included p k (g := g) h]
  change trace (S.rep (g ^ (k+1))⁻¹).transpose = _
  rw [trace_transpose, inv_pow]

/-- A uniform bound follows from the finite group, even for a nonunitary basis. -/
theorem bounded [Finite G] : ∃ C : ℝ, ∀ r, ‖S.character r‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun g : G => ‖trace (S.rep g)‖)).bddAbove
  refine ⟨max C 0, ?_⟩
  rintro ⟨q, j⟩
  cases h : S.frob q with
  | none => rw [S.omitted q j h, norm_zero]; exact le_max_right _ _
  | some g =>
    rw [S.included q j h]
    exact le_max_of_le_left (hC ⟨g ^ (j + 1), rfl⟩)

/-- On an isolated return the primitive time circle contributes log p once. -/
theorem isolated_mass {H : Type*} [Group H] [Fintype H] (φ : 𝓢(ℝ, ℂ))
    (only_at : ∀ m : ℤ, m ≠ (↑(k+1 : ℕ) : ℤ) → φ (m * Real.log p.val) = 0) :
    S.character (p, k) * PrimitivePacketTrace.measured (fun _ : H => 1) φ (Real.log p.val) =
      S.character (p, k) * (Real.log p.val : ℂ) * φ ((k+1 : ℕ) * Real.log p.val) := by
  rw [PrimitivePacketTrace.mass_at_return φ (Real.log_pos (by exact_mod_cast p.property.one_lt))
    (↑(k+1 : ℕ)) only_at, mul_assoc]
  push_cast
  rfl

def packet (s : ℂ) (r : Nat.Primes × ℕ) : ℂ := S.character r * laplaceTerm s r

theorem summable_packet [Finite G] {s : ℂ} (hs : 1 < s.re) : Summable (S.packet s) := by
  obtain ⟨C, hC⟩ := S.bounded
  apply ((summable_norm_forward hs).mul_left C).of_norm_bounded
  intro r
  rw [packet, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC r) (norm_nonneg _)

theorem packet_series [Finite G] {s : ℂ} (hs : 1 < s.re) :
    HasSum (S.packet s) (LSeries (weightedCoefficient S.character) s) := by
  have h := (S.summable_packet hs).hasSum
  have he := ((weighted_hasSum_iff S.character s _).mp h).LSeries_eq
  rw [he]
  exact h

theorem coefficient :
    weightedCoefficient S.character (primePower (p, k)) =
      S.character (p, k) * (Real.log p.val : ℂ) := by
  rw [weightedCoefficient, primePower_injective.extend_apply]
  simp only [primePower, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    ArithmeticFunction.vonMangoldt_apply_prime p.property]

open Filter in
theorem zeta_rigidity
    (h : ∀ᶠ x : ℝ in atTop, HasSum (S.packet x) (-deriv riemannZeta x / riemannZeta x)) :
    ∀ r, S.character r = 1 :=
  forward_weights_unique _ h

end Circle

/-- The original scalar packet at every prime. -/
def scalar : Circle Unit (Fin 1) where
  rep := 1
  frob := fun _ => some ()

@[simp] theorem scalar_character (r : Nat.Primes × ℕ) : scalar.character r = 1 := by
  simp [Circle.character, Circle.localMatrix, scalar]

end
end Curvy.Frobenius
