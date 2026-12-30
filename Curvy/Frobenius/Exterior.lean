module

public import Curvy.Frobenius.Contraction
public import Curvy.Frobenius.Packet
public import Curvy.ExteriorReturns

/-! # Frobenius on the two local exterior differentials

The residue transfer carries a matrix on each fibre. Reverse time
transposes the residue map and takes the contragredient on the fibre.
The determinant computation and the power-trace computation are independent.
-/

@[expose] public section
namespace Curvy.Frobenius
open Geometry Descent Matrix Kronecker Complex Contour PacketPrimeTrace
noncomputable section

local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The existing half-density operator, extended to complex scalars. -/
def half (p : Nat.Primes) (d : ℕ) := (transfer p.val d).map (⇑ofRealHom)

theorem half_weight (p : Nat.Primes) (d : ℕ) (s : ℂ) :
    weight p.val s • half p d =
      ((p.val : ℂ) ^ (-s)) • (pullback (fun i : Cell p.val d => (p.val : Cell p.val d) * i) :
        Matrix (Cell p.val d) (Cell p.val d) ℂ) := by
  ext i j
  have h := pencil_apply p.val d s i j
  rw [pencil, Matrix.sub_apply, Matrix.one_apply] at h
  rw [show half p d = (transfer p.val d).map ofReal from rfl, sub_right_inj.mp h]
  simp [pullback, mul_ite]

theorem tensor_det (p : Nat.Primes) (d : ℕ) (s : ℂ) (A : Matrix ι ι ℂ) :
    det (1 - weight p.val s • (half p d ⊗ₖ A)) =
      det (1 - ((p.val : ℂ)^(-s)) • A) := by
  rw [← smul_kronecker, half_weight, smul_kronecker, ← kronecker_smul]
  let f := fun i : Cell p.val d => (p.val : Cell p.val d) * i
  refine det_contraction _ d f 0 ?_
  intro i
  have hi (m : ℕ) : f^[m] i = (p.val : Cell p.val d)^m * i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  rw [hi, ← Nat.cast_pow, show (↑(p.val ^ d) : Cell p.val d) = 0 from ZMod.natCast_self _,
    zero_mul]

namespace Circle
variable (S : Circle G ι) (p : Nat.Primes) (d : ℕ)

def direct := half p d ⊗ₖ S.localMatrix p
def opposite := (half p d).transpose ⊗ₖ S.dual.localMatrix p

def rightPencil (s : ℂ) := 1 - weight p.val s • S.direct p d
def leftPencil (s : ℂ) := 1 - weight p.val (1-s) • S.opposite p d

/-- The local Euler denominator at X, with value one for omitted factors. -/
def euler (X : ℂ) := det (1 - X • S.localMatrix p)

/-- The Euler polynomial itself descends to conjugacy classes. -/
theorem conjugate_euler (a : Nat.Primes → G) (X : ℂ) :
    (S.conjugate a).euler p X = S.euler p X := by
  cases h : S.frob p with
  | none => simp [euler, localMatrix, conjugate, h]
  | some g =>
    simp only [euler, localMatrix, conjugate, h, Option.map_some, Option.elim_some]
    rw [mul_assoc, map_mul, ← Matrix.mul_smul, det_one_sub_mul_comm, Matrix.smul_mul,
      ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

theorem det_right (s : ℂ) :
    det (S.rightPencil p d s) = S.euler p ((p.val : ℂ)^(-s)) :=
  tensor_det p d s _

theorem det_left (s : ℂ) :
    det (S.leftPencil p d s) = S.dual.euler p ((p.val : ℂ)^(-(1-s))) := by
  have ht : (S.opposite p d).transpose = half p d ⊗ₖ (S.dual.localMatrix p).transpose := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rfl
  rw [leftPencil, ← det_transpose, transpose_sub, transpose_one, transpose_smul, ht,
    tensor_det, euler, ← det_transpose (1 - _ • S.dual.localMatrix p), transpose_sub,
    transpose_one, transpose_smul]

theorem omitted_euler (h : S.frob p = none) (X : ℂ) : S.euler p X = 1 := by
  simp [euler, localMatrix, h]

/-- The connecting map on residue cells acts trivially on the coefficient space. -/
def liftCells {e : ℕ} (h : d ≤ e) :=
  (inflate p.val d h).map (⇑ofRealHom) ⊗ₖ (1 : Matrix ι ι ℂ)

theorem right_square {e : ℕ} (h : d ≤ e) (s : ℂ) :
    S.rightPencil p e s * liftCells p d h =
      liftCells p d h * S.rightPencil p d s := by
  have he := congrArg (fun A => Matrix.map A (⇑ofRealHom)) (forward_square p.val d h)
  simp only [Matrix.map_mul] at he
  rw [rightPencil, rightPencil, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  simp only [direct, liftCells, half, ← mul_kronecker_mul, he, Matrix.one_mul, Matrix.mul_one]

theorem left_square {e : ℕ} (h : d ≤ e) (s : ℂ) :
    (liftCells p d h).transpose * S.leftPencil p e s =
      S.leftPencil p d s * (liftCells p d h).transpose := by
  have he := congrArg (fun A => Matrix.map A (⇑ofRealHom)) (forward_square p.val d h)
  simp only [Matrix.map_mul] at he
  have ht := congrArg Matrix.transpose he
  simp only [transpose_mul] at ht
  have hi : (liftCells (ι := ι) p d h).transpose =
      ((inflate p.val d h).map (⇑ofRealHom)).transpose ⊗ₖ (1 : Matrix ι ι ℂ) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [liftCells, Matrix.one_apply, eq_comm]
  rw [hi, leftPencil, leftPencil, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [opposite, half, ← mul_kronecker_mul, ht, Matrix.one_mul, Matrix.mul_one]

theorem direct_trace (m : ℕ) :
    trace (S.direct p d ^ m) =
      (↑(trace (transfer p.val d ^ m)) : ℂ) * trace (S.localMatrix p ^ m) := by
  rw [direct, tensor_power, trace_kronecker, half, ← Matrix.map_pow, ← AddMonoidHom.map_trace]
  rfl

theorem opposite_trace (m : ℕ) :
    trace (S.opposite p d ^ m) =
      (↑(trace (transfer p.val d ^ m).transpose) : ℂ) * trace (S.dual.localMatrix p ^ m) := by
  rw [opposite, tensor_power, trace_kronecker, ← transpose_pow, trace_transpose, trace_transpose,
    half, ← Matrix.map_pow, ← AddMonoidHom.map_trace]
  rfl

variable (D : Levels)

/-- Signed logarithmic return in the right exterior convention. -/
def rightReturn (s : ℂ) (r : Packet) : ℂ :=
  -↑(Real.log r.1.val) * (weight r.1.val s ^ (r.2+1) *
    trace (S.direct r.1 (D r.1) ^ (r.2+1)))

/-- The second exterior direction acts on the dual. -/
def leftReturn (s : ℂ) (r : Packet) : ℂ :=
  ↑(Real.log r.1.val) * (weight r.1.val (1-s) ^ (r.2+1) *
    trace (S.opposite r.1 (D r.1) ^ (r.2+1)))

theorem right_factor (s : ℂ) (r : Packet) :
    S.rightReturn D s r = S.character r * forwardReturn D r.1 s r.2 := by
  rw [rightReturn, direct_trace]
  simp only [character, forwardReturn]
  ring

theorem left_factor (s : ℂ) (r : Packet) :
    S.leftReturn D s r = S.dual.character r * reverseReturn D r.1 s r.2 := by
  rw [leftReturn, opposite_trace]
  simp only [character, reverseReturn]
  ring

theorem reflect (s : ℂ) (r : Packet) :
    S.leftReturn D s r = -S.dual.rightReturn D (1-s) r := by
  rw [left_factor, right_factor, reverse_value, mul_neg]

theorem right_packet (s : ℂ) (r : Packet) :
    S.rightReturn D s r = -S.packet s r := by
  have hp : (r.1.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.1.property.ne_zero
  rw [right_factor, forward_value, packet, laplaceTerm, cpow_def_of_ne_zero hp,
    ← Complex.exp_nat_mul, natCast_log]
  push_cast
  ring_nf

theorem left_packet (s : ℂ) (r : Packet) :
    S.leftReturn D s r = S.dual.packet (1-s) r := by
  rw [reflect, right_packet, neg_neg]

def signed (g : ℝ → ℝ) (r : Packet) :=
  S.rightReturn D (1/2) r * g (time r) - S.leftReturn D (1/2) r * g (-time r)

theorem signed_conjugate (a : Nat.Primes → G) (g : ℝ → ℝ) :
    (S.conjugate a).signed D g = S.signed D g := by
  funext ⟨q, k⟩
  simp only [signed, right_factor, left_factor, conjugate_dual, conjugate_character]

theorem signed_change_depth (D' : Levels) (g : ℝ → ℝ) :
    S.signed D g = S.signed D' g := by
  funext r
  rw [signed, signed, right_packet, right_packet, left_packet, left_packet]

end Circle
end
end Curvy.Frobenius
