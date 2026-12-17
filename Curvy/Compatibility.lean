module

public import Std

@[expose] public section

set_option autoImplicit false

namespace Curvy.Compatibility

/-- A finite list of tests that are eventually valid has one common
threshold. The approximant is the same index n for all tests. -/
theorem finite_threshold {I : Type} (tests : List I) (ok : I → Nat → Prop)
    (h : ∀ i ∈ tests, ∃ N : Nat, ∀ n : Nat, N ≤ n → ok i n) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ i ∈ tests, ok i n := by
  induction tests with
  | nil =>
    exact ⟨0, fun _ _ i hi => by simp at hi⟩
  | cons a xs ih =>
    obtain ⟨A, ha⟩ := h a (by simp)
    obtain ⟨B, hb⟩ := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    refine ⟨max A B, ?_⟩
    intro n hn i hi
    rcases List.mem_cons.mp hi with eq | mem
    · subst i
      exact ha n (Nat.le_trans (Nat.le_max_left A B) hn)
    · exact hb n (Nat.le_trans (Nat.le_max_right A B) hn) i mem

/-- An unbounded test family needs a uniformity argument: every individual
test eventually passes, but no common threshold works. -/
theorem infinite_threshold_failure :
    (∀ i : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → i ≤ n) ∧
    ¬ (∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ i : Nat, i ≤ n) := by
  constructor
  · intro i
    exact ⟨i, fun _ h => h⟩
  · rintro ⟨N, h⟩
    have bad := h N (Nat.le_refl N) (N + 1)
    omega

/-- Literal functions glue when they agree on the actual overlap.
No assertion about positivity, probability or higher descent is implicit. -/
theorem glue_two {I V : Type} (A B : I → Prop) [DecidablePred A]
    (f g : I → V) :
    (∃ t : I → V, (∀ i, A i → t i = f i) ∧
      (∀ i, B i → t i = g i)) ↔ (∀ i, A i → B i → f i = g i) := by
  constructor
  · rintro ⟨t, hf, hg⟩ i ha hb
    exact (hf i ha).symm.trans (hg i hb)
  · intro agree
    refine ⟨fun i => if A i then f i else g i, ?_, ?_⟩
    · intro i ha
      simp [ha]
    · intro i hb
      by_cases ha : A i
      · simpa [ha] using agree i ha hb
      · simp [ha]

/-- Apply a finite sequence of operations to a local law. -/
def smooth {X : Type} : List (X → X) → X → X
  | [], x => x
  | f :: fs, x => smooth fs (f x)

/-- Every operation preserving an observable leaves it unchanged after
any finite sequence. -/
theorem smooth_preserves {X Y : Type} (obs : X → Y)
    (ops : List (X → X)) (h : ∀ f ∈ ops, ∀ x, obs (f x) = obs x)
    (x : X) : obs (smooth ops x) = obs x := by
  induction ops generalizing x with
  | nil => rfl
  | cons f fs ih =>
    change obs (smooth fs (f x)) = obs x
    rw [ih (fun g hg => h g (List.mem_cons_of_mem f hg)) (f x)]
    exact h f (by simp) x

/-- An update that preserves an incompatible reading cannot glue it. -/
theorem preserved_mismatch {A B Y : Type} (f : A → Y) (g : B → Y)
    (a a' : A) (b b' : B) (ha : f a' = f a) (hb : g b' = g b)
    (bad : f a ≠ g b) : f a' ≠ g b' := by
  intro eq
  exact bad (ha.symm.trans (eq.trans hb))

/-- A pair table with mass q on each opposite pair and zero elsewhere.
Division by 2q gives the corresponding rational law for q > 0. -/
def opposite (q : Nat) (a b : Bool) : Nat :=
  if a = b then 0 else q

theorem opposite_marginals (q : Nat) (a : Bool) :
    opposite q a false + opposite q a true = q ∧
    opposite q false a + opposite q true a = q := by
  cases a <;> simp [opposite]

/-- All three pairs have the same uniform singleton marginals, but
no nonnegative integer joint table has all three opposite laws.
This also rules out rational joint laws by clearing denominators. -/
theorem no_joint_opposite (q : Nat) (hq : 0 < q)
    (w : Bool → Bool → Bool → Nat)
    (ab : ∀ a b, w a b false + w a b true = opposite q a b)
    (ac : ∀ a c, w a false c + w a true c = opposite q a c)
    (bc : ∀ b c, w false b c + w true b c = opposite q b c) : False := by
  have x := ab false true
  have y := ac false false
  have z := bc true true
  simp [opposite] at x y z
  omega

/-- At finite precision an expanding dyadic denominator outruns any fixed
numerator budget. -/
theorem dyadic_dominates (r : Nat) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- A nonnegative rational mass a/b underneath 2^(-r) at every r
has zero numerator. The written real argument uses only monotonicity. -/
theorem rational_mass_zero (a b : Nat)
    (h : ∀ r : Nat, a * 2 ^ r ≤ b) : a = 0 := by
  by_cases hz : a = 0
  · exact hz
  · have ha : 1 ≤ a := by omega
    have le : 2 ^ b ≤ a * 2 ^ b := by
      simpa using Nat.mul_le_mul_right (2 ^ b) ha
    have bound := h b
    have grow := dyadic_dominates b
    omega

end Curvy.Compatibility

