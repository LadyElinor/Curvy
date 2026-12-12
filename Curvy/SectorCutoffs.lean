module

public import Curvy.FrobeniusWitness
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Cutoff dependence of the alternating trace on the scalar image

Include all phase orders 3 through 3^A and a finite set of odd primes S.
Even an increasing exhaustion of both indices permits an arbitrary
integer sequence of these finite alternating sums.
-/

@[expose] public section

namespace Curvy.SectorCutoffs

open Finset

abbrev OddPrime := {p : ℕ // p.Prime ∧ p ≠ 2}

/-- Cubing has label zero. Other primes detect at most one phase order. -/
noncomputable def label (p : OddPrime) : ℕ :=
  if p.val = 3 then 0 else (orderOf (3 : ZMod p.val)).factorization 3

noncomputable def contribution (a : ℕ) (S : Finset OddPrime) : ℤ :=
  1 - ((S.filter fun p => label p = a).card : ℤ)

noncomputable def total (A : ℕ) (S : Finset OddPrime) : ℤ :=
  ∑ a ∈ Icc 1 A, contribution a S

theorem total_eq (A : ℕ) (S : Finset OddPrime) :
    total A S = (A : ℤ) - ((S.filter fun p => label p ∈ Icc 1 A).card : ℤ) := by
  unfold total contribution
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp only [← sum_boole]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem infinitely_many_first : {p : OddPrime | label p = 1}.Infinite := by
  obtain ⟨q, hq, h⟩ := FrobeniusWitness.witnesses 0
  let f : ℕ → OddPrime := fun k => ⟨q k, (h k).1, (h k).2.1⟩
  have hf : Function.Injective f := fun _ _ he => hq (congrArg Subtype.val he)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k, rfl⟩
  change label (f k) = 1
  have h3 : ¬ 3 ∣ 2^(k+1) := fun hd =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  simp only [label, f, (h k).2.2.1, ite_false, (h k).2.2.2, Nat.zero_add, pow_one]
  rw [Nat.factorization_mul (by simp) (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3, Nat.prime_three.factorization_self, zero_add]

/-- Enlarge any prescribed finite cutoffs and realize an exact target. -/
theorem enlarge (A₀ : ℕ) (S₀ : Finset OddPrime) (z : ℤ) :
    ∃ A : ℕ, ∃ S : Finset OddPrime, A₀ < A ∧ S₀ ⊆ S ∧ total A S = z := by
  let A := A₀ + S₀.card + z.toNat + 1
  let good := fun p : OddPrime => label p ∈ Icc 1 A
  let m := (S₀.filter good).card
  have hm : m ≤ S₀.card := card_filter_le _ _
  obtain ⟨T, ht, nt⟩ := (infinitely_many_first.sdiff S₀.finite_toSet).exists_subset_card_eq
    ((A : ℤ) - m - z).toNat
  have hall : T.filter good = T := by
    apply filter_true_of_mem
    intro p hp
    have he : label p = 1 := (ht hp).1
    exact mem_Icc.mpr ⟨he.ge, he.le.trans (by unfold A; omega)⟩
  have hdis : Disjoint (S₀.filter good) T :=
    disjoint_left.mpr fun _ hp ht' => (ht ht').2 (mem_filter.mp hp).1
  refine ⟨A, S₀ ∪ T, by unfold A; omega, subset_union_left, ?_⟩
  rw [total_eq, filter_union, hall, card_union_of_disjoint hdis, nt]
  change (A : ℤ) - ((m + ((A : ℤ) - m - z).toNat : ℕ) : ℤ) = z
  unfold A
  omega

/-- Both cutoffs grow and every odd prime is eventually included. Each
stage can have an independently specified signed scalar contribution. -/
theorem arbitrary_exhaustion (target : ℕ → ℤ) :
    ∃ A : ℕ → ℕ, ∃ S : ℕ → Finset OddPrime, StrictMono A ∧ Monotone S ∧
      ∀ n, n ≤ A n ∧ (∀ p : OddPrime, p.val ≤ n → p ∈ S n) ∧ total (A n) (S n) = target n := by
  let small := fun n => (range (n+1)).subtype (fun p => p.Prime ∧ p ≠ 2)
  choose a s ha hs ht using enlarge
  let step := fun (n : ℕ) (u : ℕ × Finset OddPrime) =>
    (a (max u.1 n) (u.2 ∪ small n) (target n), s (max u.1 n) (u.2 ∪ small n) (target n))
  let seq : ℕ → ℕ × Finset OddPrime := Nat.rec (0, ∅) step
  have prop (n : ℕ) : max (seq n).1 n < (seq (n+1)).1 ∧
      (seq n).2 ∪ small n ⊆ (seq (n+1)).2 ∧ total (seq (n+1)).1 (seq (n+1)).2 = target n :=
    ⟨ha _ _ _, hs _ _ _, ht _ _ _⟩
  refine ⟨fun n => (seq (n+1)).1, fun n => (seq (n+1)).2,
    strictMono_nat_of_lt_succ (fun n => lt_of_le_of_lt (le_max_left _ _) (prop (n+1)).1),
    monotone_nat_of_le_succ (fun n => subset_trans subset_union_left (prop (n+1)).2.1), ?_⟩
  intro n
  refine ⟨le_trans (le_max_right _ _) (prop n).1.le, ?_, (prop n).2.2⟩
  exact fun p hp => (prop n).2.1 (mem_union_right _ (mem_subtype.mpr (mem_range.mpr
    (Nat.lt_succ_of_le hp))))

end Curvy.SectorCutoffs
