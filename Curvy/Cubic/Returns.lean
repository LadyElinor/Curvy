module

public import Curvy.Cubic.FixedLine
public import Curvy.Frobenius.Global

/-! # Arithmetic prime circles for the standard cubic representation

We keep the two ranks in separate summands with disjoint prime support.
Adding their returns and multiplying their determinants restores the
factor at 229 in the same packet and exterior conventions.
-/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial Ideal Matrix Frobenius Descent
noncomputable section

/-- Independence of both the prime upstairs and the arithmetic lift. -/
theorem independent {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsSplittingField ℚ K poly] {p : ℕ} [Fact p.Prime] (hp : p ≠ 229)
    (F : Frame K) (P T : Place K p) {σ τ : Gal(K/ℚ)}
    (hσ : IsArithFrobAt ℤ σ P.Q) (hτ : IsArithFrobAt ℤ τ T.Q) :
    IsConj (F.action σ) (F.action τ) := by
  let := P.finite
  let := T.finite
  rw [P.unique F hp hσ P.is_frob, T.unique F hp hτ T.is_frob]
  obtain ⟨c,hc⟩ := isConj_iff.mp (isConj_arithFrobAt ℤ Gal(K/ℚ) P.Q T.Q
    ((P.Q.over_def (rational p)).symm.trans (T.Q.over_def (rational p))))
  exact isConj_iff.mpr ⟨F.action c, by rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg F.action hc⟩

def place (p : ℕ) [Fact p.Prime] : Place L p := (place_exists L p).some

def permutation (p : Nat.Primes) : S₃ :=
  let : Fact p.val.Prime := ⟨p.property⟩
  roots.action (place p.val).frob

def main : Circle S₃ (Fin 2) :=
  RankTwo.exampleCircle fun p => if p.val = 229 then none else some (permutation p)

def line : Circle Unit (Fin 1) where
  rep := 1
  frob p := if p.val = 229 then some () else none

def p₂ : Nat.Primes := ⟨2, by decide⟩
def p₃ : Nat.Primes := ⟨3, by decide⟩
def bad : Nat.Primes := ⟨229, prime229⟩

def returns (r : Nat.Primes × ℕ) := main.character r + line.character r
def euler (p : Nat.Primes) (X : ℂ) := main.euler p X * line.euler p X

theorem at_good (p : Nat.Primes) (hp : p.val ≠ 229) :
    (∀ k, returns (p,k) = trace (RankTwo.standard (permutation p ^ (k+1)))) ∧
    (∀ X, euler p X = main.euler p X) := by
  have hm : main.frob p = some (permutation p) := ite_eq_right hp
  have hl : line.frob p = none := ite_eq_right hp
  constructor
  · intro k
    rw [returns, line.omitted p k hl, add_zero, main.included p k hm]
    rfl
  · intro X
    rw [euler, line.omitted_euler p hl, mul_one]

private theorem transported (p : Nat.Primes) (hp : p.val ≠ 229)
    {g : S₃} (h : ∃ b : S₃, b⁻¹ * permutation p * b = g) :
    ∃ labels : Nat.Primes → Option S₃, labels p = some g ∧
      (∀ k, returns (p,k) = (RankTwo.exampleCircle labels).character (p,k)) ∧
      (∀ X, euler p X = (RankTwo.exampleCircle labels).euler p X) := by
  obtain ⟨b,hb⟩ := h
  let a := fun _ : Nat.Primes => b⁻¹
  have hm : main.frob p = some (permutation p) := ite_eq_right hp
  refine ⟨(main.conjugate a).frob, ?_, ?_, ?_⟩
  · simp [Circle.conjugate, hm, a, hb]
  · intro k
    rw [returns, line.omitted p k (ite_eq_right hp), add_zero]
    exact (main.conjugate_character p k a).symm
  · intro X
    rw [(at_good p hp).2]
    exact (main.conjugate_euler p a X).symm

theorem two :
    returns (p₂,0) = 0 ∧ returns (p₂,1) = 2 ∧
    (∀ k, returns (p₂,k+2) = returns (p₂,k)) ∧
    ∀ X, euler p₂ X = 1 - X ^ 2 := by
  obtain ⟨l,hl,hr,he⟩ := transported p₂ (by decide) (g := RankTwo.two)
    ((place 2).at_two roots (place 2).is_frob)
  simp_rw [hr, he]
  obtain ⟨a,b,c⟩ := RankTwo.transposition l p₂ hl
  exact ⟨a,b,c,(RankTwo.hidden_return l p₂ hl).2.1⟩

theorem three :
    returns (p₃,0) = -1 ∧ returns (p₃,1) = -1 ∧ returns (p₃,2) = 2 ∧
    (∀ k, returns (p₃,k+3) = returns (p₃,k)) ∧
    ∀ X, euler p₃ X = 1 + X + X ^ 2 := by
  obtain ⟨l,hl,hr,he⟩ := transported p₃ (by decide) (g := RankTwo.three)
    ((place 3).at_three roots (place 3).is_frob)
  simp_rw [hr, he]
  obtain ⟨a,b,c,h⟩ := RankTwo.three_cycle l p₃ hl
  refine ⟨a,b,c,h,fun X => ?_⟩
  rw [RankTwo.reconstruct, a, b]
  ring

/-- The ramified summand realizes the restriction at any prime above 229.
In particular the choice of lift cannot affect this matrix. -/
theorem realize_line (P : Place L 229) :
    ∃ b, P.Adapted roots b ∧
      (∀ v, P.Fixed roots b v ↔ v ∈ LinearMap.range diagonalLine) ∧
      ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ P.Q → ∀ u : Fin 1 → ℂ,
        RankTwo.standard (roots.inBasis b σ) *ᵥ diagonalLine u =
          diagonalLine (line.localMatrix bad *ᵥ u) := by
  obtain ⟨b,hb⟩ := P.adapted_exists roots
  exact ⟨b,hb,P.fixed_iff_line roots hb,fun _ h => P.restricted roots hb h⟩

theorem at_229 : (∀ k, returns (bad,k) = 1) ∧ ∀ X, euler bad X = 1-X := by
  have hm : main.frob bad = none := rfl
  have hl : line.localMatrix bad = 1 := rfl
  constructor
  · intro k
    rw [returns, main.omitted bad k hm, zero_add]
    change trace (line.localMatrix bad ^ (k+1)) = 1
    simp [hl]
  · intro X
    rw [euler, main.omitted_euler bad hm, one_mul, Circle.euler, hl, det_fin_one]
    simp

local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

theorem pencil (p : Nat.Primes) (d : ℕ) (s : ℂ) :
    det (main.rightPencil p d s) * det (line.rightPencil p d s) =
      euler p ((p.val : ℂ)^(-s)) := by rw [Circle.det_right, Circle.det_right, euler]

theorem packets (D : Levels) (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    main.rightReturn D s (p,k) + line.rightReturn D s (p,k) =
      returns (p,k) * forwardReturn D p s k := by
  rw [Circle.right_factor, Circle.right_factor, returns, add_mul]

end
end Curvy.CubicField
