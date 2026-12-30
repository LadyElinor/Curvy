module

public import Curvy.Frobenius.Exterior
public import Curvy.PacketAveraging
public import Curvy.TwoLabelComplex

/-! # The same coefficient on packet labels and the exterior transfer

Tensor the two-label differential with the identity on the Frobenius
space. The difference mode cancels in every power. The common mode
agrees with the trace from averaging any nonempty finite label set.
-/

@[expose] public section
namespace Curvy.Frobenius.Circle
open Matrix Complex Kronecker TwoLabel Descent
noncomputable section

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

def labelMap (ι : Type*) [DecidableEq ι] :=
  TwoLabel.differential.map (⇑ofRealHom) ⊗ₖ (1 : Matrix ι ι ℂ)

variable (S : Circle G ι) (p : Nat.Primes)

def even (a b : ℝ) := (evenReturn a b).map (⇑ofRealHom) ⊗ₖ S.localMatrix p
def odd (b : ℝ) := (oddReturn b).map (⇑ofRealHom) ⊗ₖ S.localMatrix p

theorem label_chain (a b : ℝ) :
    labelMap ι * S.even p a b = S.odd p b * labelMap ι := by
  have he := congrArg (fun A => Matrix.map A (⇑ofRealHom))
    ((return_commutes_iff a b b).mpr rfl)
  simp only [Matrix.map_mul] at he
  simp only [labelMap, even, odd, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, he]

def alternating (a b : ℝ) (k : ℕ) :=
  trace (S.even p a b ^ (k+1)) - trace (S.odd p b ^ (k+1))

theorem alternating_eq (a b : ℝ) (k : ℕ) :
    S.alternating p a b k = (a : ℂ)^(k+1) * S.character (p,k) := by
  have he := congrArg (fun x => ofRealHom x) (supertrace_pow a b (k+1))
  rw [supertrace, map_sub, map_pow] at he
  rw [alternating, even, odd, tensor_power, tensor_power, trace_kronecker, trace_kronecker,
    ← Matrix.map_pow, ← Matrix.map_pow, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace,
    ← sub_mul, he]
  rfl

variable (Q : Type*) [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem averaged_trace (k : ℕ) :
    trace (((Packet.average Q).map (⇑(Rat.castHom ℂ)) ⊗ₖ S.localMatrix p) ^ (k+1)) =
      S.character (p,k) := by
  have hi (j : ℕ) : Packet.average Q ^ (j+1) = Packet.average Q := by
    induction j with
    | zero => rw [pow_one]
    | succ j ih => rw [pow_succ, ih, Packet.average_idempotent]
  rw [tensor_power, trace_kronecker, ← Matrix.map_pow, hi, ← AddMonoidHom.map_trace,
    Packet.trace_average, map_one, one_mul]
  rfl

theorem labels_to_exterior (D : Levels) (b : ℝ) (s : ℂ) (k : ℕ) :
    S.rightReturn D s (p,k) =
      S.alternating p 1 b k * forwardReturn D p s k ∧
    S.leftReturn D s (p,k) =
      S.dual.alternating p 1 b k * reverseReturn D p s k := by
  simp only [right_factor, left_factor, alternating_eq, ofReal_one, one_pow, one_mul, and_self]

end
end Curvy.Frobenius.Circle
