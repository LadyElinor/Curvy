module

public import Std

@[expose] public section

set_option autoImplicit false

namespace Curvy.PrimeGasRecurrence

/-- Sum the rational values at indices 0 through n-1. -/
def prefixSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

theorem prefixSum_congr (f g : Nat → Rat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prefixSum_const (x : Rat) (n : Nat) :
    prefixSum (fun _ => x) n = (n : Rat) * x := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, ih, Rat.natCast_add, Rat.add_mul]
    simp

theorem pow_add (q : Rat) (a b : Nat) :
    q ^ (a+b) = q ^ a * q ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

/-- A single-prime logarithm coefficient at positive repetition j+1.
The arithmetic specialization is q = p^(-beta), beta > 1. -/
def logWeight (q : Rat) (j : Nat) : Rat :=
  q ^ (j+1) / ((j+1 : Nat) : Rat)

/-- Multiplication by the repetition removes the logarithmic denominator. -/
theorem repetition_weight (q : Rat) (j : Nat) :
    logWeight q j * ((j+1 : Nat) : Rat) = q ^ (j+1) := by
  exact Rat.div_mul_cancel (fun h0 => Nat.succ_ne_zero j (Rat.natCast_eq_zero_iff.mp h0))

/-- The coefficient recurrence of E' = L' E, with
L = sum of logWeight(q,j) z^(j+1). This is a rational finite-sum
predicate; no analytic convergence or power-series library is implicit. -/
def expRec (q : Rat) (c : Nat → Rat) : Prop :=
  c 0 = 1 ∧ ∀ n, c (n+1) * ((n+1 : Nat) : Rat) =
    prefixSum (fun j => c (n-j) * (logWeight q j * ((j+1 : Nat) : Rat))) (n+1)

theorem geometric_sum (q : Rat) (n : Nat) :
    prefixSum (fun j => q ^ (n-j) *
      (logWeight q j * ((j+1 : Nat) : Rat))) (n+1) =
      q ^ (n+1) * ((n+1 : Nat) : Rat) := by
  calc
    _ = prefixSum (fun _ => q ^ (n+1)) (n+1) := by
      apply prefixSum_congr
      intro j hj
      rw [repetition_weight, ← pow_add]
      have h : n-j+(j+1) = n+1 := by omega
      rw [h]
    _ = _ := by rw [prefixSum_const, Rat.mul_comm]

/-- The geometric coefficients satisfy the finite recurrence for all q,
including the degenerate q = 0. -/
theorem geometric_satisfies (q : Rat) : expRec q (fun n => q^n) := by
  constructor
  · simp
  · intro n
    exact (geometric_sum q n).symm

/-- Any rational sequence satisfying the formal exponential recurrence
is exactly the geometric sequence. No sign or nonzero hypothesis on q. -/
theorem expRec_unique (q : Rat) (c : Nat → Rat) (h : expRec q c) :
    ∀ n, c n = q ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa using h.1
    | succ n =>
      have hs : prefixSum
          (fun j => c (n-j) * (logWeight q j * ((j+1 : Nat) : Rat))) (n+1) =
          prefixSum
          (fun j => q ^ (n-j) * (logWeight q j * ((j+1 : Nat) : Rat))) (n+1) := by
        apply prefixSum_congr
        intro j hj
        rw [ih (n-j) (by omega)]
      have he := (h.2 n).trans (hs.trans (geometric_sum q n))
      have hn : ((n+1 : Nat) : Rat) ≠ 0 :=
        fun h0 => Nat.succ_ne_zero n (Rat.natCast_eq_zero_iff.mp h0)
      have hd := congrArg (fun x : Rat => x / ((n+1 : Nat) : Rat)) he
      simpa only [Rat.mul_div_cancel hn] using hd

theorem expRec_iff (q : Rat) (c : Nat → Rat) :
    expRec q c ↔ ∀ n, c n = q ^ n := by
  constructor
  · exact expRec_unique q c
  · intro h
    have he : c = fun n => q ^ n := funext h
    rw [he]
    exact geometric_satisfies q

end Curvy.PrimeGasRecurrence
