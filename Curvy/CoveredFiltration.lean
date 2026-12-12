module

public import Curvy.SectorCutoffs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Traces through the phase orders witnessed by the primes so far

At a numerical prime cutoff include all successive phase levels starting
at one that have a witness. Enlarging the prime set decreases the trace.
Every phase level eventually appears, and duplicate witnesses at the
first level alone force the trace to tend to minus infinity.
-/

@[expose] public section

namespace Curvy.CoveredFiltration

open Finset Filter SectorCutoffs

/-- Each of the indicated positive levels occurs as the label of a prime in S. -/
def Covered (A : ℕ) (S : Finset OddPrime) : Prop := Icc 1 A ⊆ S.image label

/-- The largest depth through which every level has been seen. -/
noncomputable def depth (S : Finset OddPrime) : ℕ := by
  classical
  exact Nat.findGreatest (fun a => Covered a S) (S.sup label)

private theorem covered_zero (S : Finset OddPrime) : Covered 0 S := by
  intro a ha
  have := mem_Icc.mp ha
  omega

theorem depth_covered (S : Finset OddPrime) : Covered (depth S) S := by
  classical
  exact Nat.findGreatest_spec (P := fun a => Covered a S) (Nat.zero_le (S.sup label)) (covered_zero S)

theorem le_depth {A : ℕ} {S : Finset OddPrime} (h : Covered A S) : A ≤ depth S := by
  classical
  apply Nat.le_findGreatest _ h
  rcases Nat.eq_zero_or_pos A with rfl | ha
  · omega
  · obtain ⟨p, hp, he⟩ := mem_image.mp (h (mem_Icc.mpr ⟨ha, le_rfl⟩))
    exact he ▸ le_sup hp

theorem depth_mono {S T : Finset OddPrime} (hst : S ⊆ T) : depth S ≤ depth T :=
  le_depth ((depth_covered S).trans (image_subset_image hst))

private theorem contribution_nonpos {S : Finset OddPrime} {a : ℕ} (h : a ∈ S.image label) :
    contribution a S ≤ 0 := by
  obtain ⟨p, hp, he⟩ := mem_image.mp h
  have hpos := card_pos.mpr (show (S.filter fun p => label p = a).Nonempty from
    ⟨p, mem_filter.mpr ⟨hp, he⟩⟩)
  unfold contribution
  omega

/-- The excess witnesses at level one bound the entire trace from above. -/
theorem total_le_first {A : ℕ} {S : Finset OddPrime} (h : Covered A S) (hA : 1 ≤ A) :
    total A S ≤ contribution 1 S := by
  have hs : ({1} : Finset ℕ) ⊆ Icc 1 A := singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, hA⟩)
  simpa only [total, sum_singleton] using
    (sum_le_sum_of_subset_of_nonpos (f := fun a => contribution a S) hs
      (fun _ ha _ => contribution_nonpos (h ha)))

theorem total_depth_antitone {S T : Finset OddPrime} (hst : S ⊆ T) :
    total (depth T) T ≤ total (depth S) S := by
  calc
    _ ≤ ∑ a ∈ Icc 1 (depth S), contribution a T :=
      sum_le_sum_of_subset_of_nonpos (Icc_subset_Icc le_rfl (depth_mono hst))
        (fun _ ha _ => contribution_nonpos (depth_covered T ha))
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      have hm := card_le_card (filter_subset_filter (fun p => label p = a) hst)
      unfold contribution
      omega

/-- A finite numerical initial segment of the odd primes. -/
def primesThrough (n : ℕ) : Finset OddPrime :=
  (range (n+1)).subtype (fun p => p.Prime ∧ p ≠ 2)

@[simp] theorem mem_primesThrough (p : OddPrime) (n : ℕ) :
    p ∈ primesThrough n ↔ p.val ≤ n := by
  simp [primesThrough]

theorem primesThrough_mono : Monotone primesThrough :=
  fun _ _ h _ hp => (mem_primesThrough _ _).mpr (((mem_primesThrough _ _).mp hp).trans h)

private theorem exists_label (i : ℕ) : ∃ p : OddPrime, label p = i+1 := by
  obtain ⟨q, _, h⟩ := FrobeniusWitness.witnesses i
  refine ⟨⟨q 0, (h 0).1, (h 0).2.1⟩, ?_⟩
  simp only [label, (h 0).2.2.1, ite_false, (h 0).2.2.2, Nat.zero_add, pow_one]
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ (by decide)), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2), zero_add,
    Nat.factorization_pow_self Nat.prime_three]

theorem depth_tendsto : Tendsto (fun n => depth (primesThrough n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  choose p hp using exists_label
  let N := (range a).sup (fun i => (p i).val)
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => le_depth ?_⟩
  intro k hk
  rcases k with _ | k
  · have := mem_Icc.mp hk
    omega
  · apply mem_image.mpr
    refine ⟨p k, (mem_primesThrough _ _).mpr ((le_sup (f := fun i => (p i).val) ?_).trans hn), hp k⟩
    exact mem_range.mpr (mem_Icc.mp hk).2

/-- Including every odd prime up to n and every consecutively witnessed
phase level forces divergence without an estimate for the density of primes. -/
theorem total_tendsto : Tendsto (fun n => total (depth (primesThrough n)) (primesThrough n))
    atTop atBot := by
  apply tendsto_atBot.mpr
  intro z
  let k := (2-z).toNat+1
  obtain ⟨W, hw, hk⟩ := infinitely_many_first.exists_subset_card_eq k
  have hW : W.Nonempty := card_pos.mp (by rw [hk]; exact Nat.succ_pos _)
  obtain ⟨w, hw'⟩ := hW
  apply eventually_atTop.mpr
  refine ⟨W.sup Subtype.val, fun n hn => ?_⟩
  have sub : W ⊆ (primesThrough n).filter (fun p => label p = 1) := fun p hp =>
    mem_filter.mpr ⟨(mem_primesThrough p n).mpr ((le_sup hp).trans hn), hw hp⟩
  have h1 : Covered 1 (primesThrough n) := by
    intro a ha
    have h := mem_Icc.mp ha
    have he : a = 1 := by omega
    exact mem_image.mpr ⟨w, (mem_filter.mp (sub hw')).1, (hw hw').trans he.symm⟩
  apply (total_le_first (depth_covered _) (le_depth h1)).trans
  have hm := card_le_card sub
  rw [hk] at hm
  unfold contribution
  dsimp [k] at hm
  omega

end Curvy.CoveredFiltration
