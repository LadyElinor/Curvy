module

public import Curvy.ReturnClasses.PrimeBlock
public import Curvy.ReturnClasses.Shared

/-! # Group four faces by prime before taking determinants

Use one simultaneous return for each prime. A coordinate with no residual
support has depth zero, so its normalized mixed contribution is one.
The face precisions and finite prime sets can increase independently.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Marked
open Companions ThreeSites Filter Polynomial
noncomputable section

abbrev Caps := Fin 4 → ℕ

variable (q : Chain) (K : Caps)

def depth (p : Nat.Primes) (j : Fin 4) :=
  Support.depth p.val (K j) (face q j).N - 1

def first (x y : ℕ) (j : Fin 4) := (face q j).b * left x y j
def second (y z : ℕ) (j : Fin 4) := (face q j).a * right y z j

/-- The common local polynomial used for both exterior axes and mixed extraction. -/
def polynomialAt (x y z : ℕ) (p : Nat.Primes) : ℤ[X][X] :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  PrimeBlock.joint p.val (depth q K p) (first q x y) (second q y z)

def coefficient (x y z : ℕ) (p : Nat.Primes) : ℝ :=
  PrimeBlock.extract p.val (depth q K p) (polynomialAt q K x y z p)

theorem separated (x y z : ℕ) (p : Nat.Primes) :
    coefficient q K x y z p =
    ∏ j, Support.primeValue (K j) (face q j) (first q x y j) (second q y z j) p := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [coefficient, polynomialAt, PrimeBlock.recover]
  apply Finset.prod_congr rfl
  intro j _
  unfold Support.primeValue Support.value depth
  dsimp only
  split
  · rename_i h
    rw [h, Nat.zero_sub, pairing_eq, pow_zero, pow_zero, ite_eq_left (Nat.modEq_one ..)]
  · rw [Joint.recover]

def support := Finset.univ.biUnion fun j => Support.primes (face q j)

theorem finite (x y z : ℕ) {S : Finset Nat.Primes} (hS : support q ⊆ S) :
    (∏ p ∈ S, coefficient q K x y z p) =
    ∏ j, Support.readout (K j) (face q j) (first q x y j) (second q y z j) := by
  simp_rw [separated]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  exact Support.finite_product _ _ _ _
    (fun _ hp => hS (Finset.mem_biUnion.mpr ⟨j,hj,hp⟩))

def signal (x y z : ℕ) := ∏' p, coefficient q K x y z p

theorem hasProd (x y z : ℕ) :
    HasProd (coefficient q K x y z)
      (∏ j, Support.readout (K j) (face q j) (first q x y j) (second q y z j)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (support q)] with S hS
  exact (finite q K x y z hS).symm

theorem finite_signal (x y z : ℕ) {S : Finset Nat.Primes} (hS : support q ⊆ S) :
    (∏ p ∈ S, coefficient q K x y z p) = signal q K x y z :=
  (finite q K x y z hS).trans (hasProd q K x y z).tprod_eq.symm

def Ready := ∀ j, Shared.level (face q j) (K j)

theorem sufficient (h : (fun j => (face q j).N) ≤ K) : Ready q K :=
  fun j i => (Support.sufficient (face q j) i).trans (h j)

theorem signal_eq (h : Ready q K) (x y z : ℕ) :
    signal q K x y z =
    ∏ j, score (face q j) (first q x y j) (second q y z j) := by
  rw [signal, (hasProd q K x y z).tprod_eq]
  exact Finset.prod_congr rfl fun j _ => Support.score_eq _ _ (h j) _ _

theorem signal_joint (h : Ready q K) (x y z : ℕ) :
    signal q K x y z = joint q x y z := by
  rw [signal_eq q K h, joint, Family.factor, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  rw [score,Family.factor]
  rfl

/-- Uniform in all marks for a fixed chain, with no order on the refinements. -/
theorem exhaustion {I : Type} {l : Filter I} {k : I → Caps} {S : I → Finset Nat.Primes}
    (hk : Tendsto k l atTop) (hs : Tendsto S l atTop) :
    ∀ᶠ i in l, ∀ x y z, (∏ p ∈ S i, coefficient q (k i) x y z p) = joint q x y z := by
  filter_upwards [hk.eventually (eventually_ge_atTop (fun j => (face q j).N)),
    hs.eventually (eventually_ge_atTop (support q))] with i hi hS x y z
  rw [finite_signal q _ x y z hS, signal_joint q _ (sufficient q _ hi)]

end
end Curvy.ReturnClasses.Marked
