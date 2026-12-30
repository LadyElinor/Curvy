module

public import Curvy.PacketAveraging
public import Curvy.TwoLabelComplex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A finite local control for classical lattice-wave models. These
identities do not identify a physical photon, zeta zero, or global trace. -/

@[expose] public section
namespace Curvy.LatticeWave

structure Population where
  e : ℚ
  w : ℚ
  n : ℚ
  s : ℚ

def mass (p : Population) : ℚ := p.e + p.w + p.n + p.s
def momentumX (p : Population) : ℚ := p.e - p.w
def momentumY (p : Population) : ℚ := p.n - p.s
def energy (p : Population) : ℚ := p.e^2 + p.w^2 + p.n^2 + p.s^2
def imbalance (p : Population) : ℚ := p.e + p.w - p.n - p.s

/-- Move opposed vertical pairs into horizontal pairs; negative d reverses it. -/
def transfer (p : Population) (d : ℚ) : Population :=
  ⟨p.e+d, p.w+d, p.n-d, p.s-d⟩

theorem transfer_conserves (p : Population) (d : ℚ) :
    mass (transfer p d) = mass p ∧
    momentumX (transfer p d) = momentumX p ∧
    momentumY (transfer p d) = momentumY p := by
  unfold mass momentumX momentumY transfer
  constructor
  · ring
  constructor <;> ring

/-- Half of the eligible pairs in each orientation exchange directions.
Rational populations avoid rounding; the integer implementation rounds down. -/
def pairMix (p : Population) : Population :=
  transfer p ((min p.n p.s - min p.e p.w)/2)

theorem pairMix_nonnegative (p : Population)
    (he : 0 ≤ p.e) (hw : 0 ≤ p.w) (hn : 0 ≤ p.n) (hs : 0 ≤ p.s) :
    0 ≤ (pairMix p).e ∧ 0 ≤ (pairMix p).w ∧
    0 ≤ (pairMix p).n ∧ 0 ≤ (pairMix p).s := by
  have hh : 0 ≤ min p.e p.w := le_min he hw
  have hv : 0 ≤ min p.n p.s := le_min hn hs
  have h1 := min_le_left p.e p.w
  have h2 := min_le_right p.e p.w
  have h3 := min_le_left p.n p.s
  have h4 := min_le_right p.n p.s
  unfold pairMix transfer
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem pairMix_conserves (p : Population) :
    mass (pairMix p) = mass p ∧
    momentumX (pairMix p) = momentumX p ∧
    momentumY (pairMix p) = momentumY p := transfer_conserves _ _

/-- Separate linear moment closure, not the microscopic min-pair rule.
It is the orthogonal projection eliminating the directional imbalance. -/
def linearMix (p : Population) : Population :=
  transfer p (-imbalance p/4)

theorem linearMix_conserves (p : Population) :
    mass (linearMix p) = mass p ∧
    momentumX (linearMix p) = momentumX p ∧
    momentumY (linearMix p) = momentumY p := transfer_conserves _ _

theorem linearMix_balance (p : Population) : imbalance (linearMix p) = 0 := by
  simp only [linearMix, transfer, imbalance]
  ring

theorem linearMix_idempotent (p : Population) :
    linearMix (linearMix p) = linearMix p := by
  change transfer (linearMix p) (-imbalance (linearMix p)/4) = linearMix p
  rw [linearMix_balance]
  simp [transfer]

theorem linearMix_squared_loss (p : Population) :
    energy p - energy (linearMix p) = imbalance p ^ 2 / 4 := by
  unfold energy linearMix transfer imbalance
  ring

theorem linearMix_not_isometric :
    ∃ p : Population, energy (linearMix p) ≠ energy p := by
  refine ⟨⟨1, 1, 0, 0⟩, ?_⟩
  norm_num [energy, linearMix, transfer, imbalance]

/-- Streaming a channel through a finite permutation preserves its sum. -/
theorem stream_preserves_sum {Q : Type*} [Fintype Q] (e : Q ≃ Q)
    (f : Q → ℚ) : (∑ q, f (e q)) = ∑ q, f q := by
  exact Equiv.sum_comp e f

/-- In the paired subspace the eligible-pair rule equals the average. -/
theorem paired_subspace (h v : ℚ) :
    pairMix ⟨h,h,v,v⟩ = ⟨(h+v)/2,(h+v)/2,(h+v)/2,(h+v)/2⟩ := by
  simp only [pairMix, transfer, min_self]
  congr 1 <;> ring

/-- Around a uniform background the min-pair collision is still nonlinear.
Adding independent east and west perturbations first changes the result. -/
theorem pairMix_not_additive :
    (pairMix ⟨1,1,0,0⟩).e ≠
      (pairMix ⟨1,0,0,0⟩).e + (pairMix ⟨0,1,0,0⟩).e := by
  norm_num [pairMix, transfer, min_def]

/-- Genuine rotation preserves squared amplitude under the unit-circle law. -/
theorem rotation_sq (a b c s : ℚ) (h : c^2+s^2 = 1) :
    (c*a-s*b)^2+(s*a+c*b)^2 = a^2+b^2 := by
  calc
    _ = (c^2+s^2)*(a^2+b^2) := by ring
    _ = _ := by rw [h, one_mul]

theorem interference_sq (a b c d : ℚ) :
    (a+c)^2+(b+d)^2 = (a^2+b^2)+(c^2+d^2)+2*(a*c+b*d) := by ring

/-- In horizontal/vertical pair-count coordinates, 50/50 averaging
is exactly Curvy's existing two-label packet projection. -/
theorem pair_packet_average (h v : ℚ) (i : Fin 2) :
    (Packet.average (Fin 2)).mulVec ![h,v] i = (h+v)/2 := by
  rw [Packet.average_mulVec]
  norm_num [Fin.sum_univ_two]
  ring

/-- The difference mode is cancelled by a matched degree-one return.
This is a local alternating trace, not a prime-orbit realization. -/
theorem pair_graded_trace (m : ℕ) :
    TwoLabel.supertrace 1 0 m = 1 := by
  rw [TwoLabel.supertrace_pow, one_pow]

end Curvy.LatticeWave
