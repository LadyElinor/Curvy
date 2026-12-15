module

public import Curvy.ReturnClasses.Resolution
public import Curvy.ReturnClasses.FourExamples

/-! # Reconstructing simultaneous relative marks

Each shift tests one residue vector. The normalized profile is a point
mass. Refining the faces independently and averaging over a fiber gives
the coarse observation, including coordinates of depth zero.
-/

@[expose] public section
namespace Curvy.ReturnClasses.PrimeBlock
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [NeZero p]
  (d u v : I → ℕ)

/-- Shift the second mark in the actual mixed determinant. -/
def profile (s : I → ℕ) : ℝ :=
  extract p d (joint p d u (v+s))

abbrev Shift (p : ℕ) (d : I → ℕ) := ∀ i, Fin (p ^ d i)

def relative : Shift p d :=
  fun i => ⟨((u i : ZMod (p ^ d i))-v i).val, ZMod.val_lt _⟩

omit [Fintype I] [DecidableEq I] in
theorem match_iff (s : Shift p d) (i : I) :
    u i ≡ v i + (s i).val [MOD p^d i] ↔ s i = relative p d u v i := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,add_comm,← sub_eq_iff_eq_add]
  constructor
  · intro h
    apply Fin.ext
    change (s i).val = ((u i : ZMod (p^d i))-v i).val
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (s i).isLt]
  · intro h
    rw [h]
    exact (ZMod.natCast_zmod_val _).symm

theorem reconstruct (s : Shift p d) :
    profile p d u v (fun i => (s i).val) =
      if s = relative p d u v then ∏ i, (p:ℝ)^d i else 0 := by
  rw [profile,recover]
  simp only [pairing_eq,Pi.add_apply,match_iff,Fintype.prod_ite_zero,funext_iff]

theorem identifiable (u' v' : I → ℕ) :
    profile p d u v = profile p d u' v' ↔ relative p d u v = relative p d u' v' := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  constructor
  · intro h
    have he := reconstruct p d u v (relative p d u v)
    rw [h,reconstruct,ite_eq_left rfl] at he
    by_contra hn
    rw [ite_eq_right hn] at he
    exact (Finset.prod_pos (fun i _ => pow_pos hp (d i))).ne he
  · intro h
    funext s
    have hr (a b : I → ℕ) (i : I) :
        a i ≡ b i + s i [MOD p^d i] ↔ (s i % p^d i) = (relative p d a b i).val := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,add_comm,← sub_eq_iff_eq_add]
      change _ ↔ _ = ((a i : ZMod (p^d i))-b i).val
      rw [← ZMod.val_natCast,eq_comm]
      exact (ZMod.val_injective _).eq_iff.symm
    simp only [profile,recover,pairing_eq,Pi.add_apply,hr,h]

theorem profile_average (s k : I → ℕ) :
    profile p d u v s =
      (∑ j : Shift p k, profile p (d+k) u v (fun i => s i + (j i).val * p^d i)) /
        ∏ i, (p:ℝ)^k i := by
  let f (i : I) (r : ℕ) := pairing p (d i + k i) (u i) (v i + s i + r*p^d i)
  have he (i : I) : pairing p (d i) (u i) (v i+s i) =
      (∑ j : Fin (p^k i), f i j) / (p:ℝ)^k i := by
    rw [Fin.sum_univ_eq_sum_range (f i),Resolution.average p (d i) (k i)]
  simp only [profile,recover,Pi.add_apply,← add_assoc,he]
  rw [Finset.prod_div_distrib,Fintype.prod_sum (fun i (j : Fin (p^k i)) => f i j)]

end
end Curvy.ReturnClasses.PrimeBlock

namespace Curvy.ReturnClasses.Marked
open Companions PrimeBlock
noncomputable section

variable (q : Chain) (K : Caps) (x y z : ℕ)

def shifted (p : Nat.Primes) (s : Caps) : ℝ :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  profile p.val (depth q K p) (first q x y) (second q y z) s

theorem unshifted (p : Nat.Primes) :
    shifted q K x y z p 0 = coefficient q K x y z p := by
  simp [shifted,profile,coefficient,polynomialAt]

/-- The caps refine independently. Only an increase in residual depth
creates new digits, including at an absent or already saturated prime. -/
theorem refinement {L : Caps} (h : K ≤ L) (p : Nat.Primes) (s : Caps) :
    let k := depth q L p - depth q K p
    shifted q K x y z p s =
      (∑ j : Shift p.val k, shifted q L x y z p
        (fun i => s i + (j i).val * p.val ^ depth q K p i)) / ∏ i, (p.val:ℝ)^k i := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  have hm : depth q K p ≤ depth q L p := by
    intro i
    unfold depth
    rw [Support.depth_eq _ p.property (face q i).hN.ne',
      Support.depth_eq _ p.property (face q i).hN.ne']
    exact Nat.sub_le_sub_right (min_le_min (h i) le_rfl) _
  have he := profile_average p.val (depth q K p) (first q x y) (second q y z)
    s (depth q L p - depth q K p)
  have hd : depth q K p + (depth q L p - depth q K p) = depth q L p :=
    funext fun i => Nat.add_sub_of_le (hm i)
  rw [hd] at he
  exact he

/-- The profile separates the two legal candidates with identical axes. -/
theorem distinguish (hK : Ready Shared.distinct K) :
    ∃ p : Nat.Primes, shifted Shared.distinct K 1 44 109 p ≠
      shifted Shared.distinct K 1 9 109 p := by
  obtain ⟨_,_,_,h₁,h₂⟩ := Four.Examples.fixed_endpoints hK
  by_contra! h
  have he : coefficient Shared.distinct K 1 44 109 = coefficient Shared.distinct K 1 9 109 := by
    funext p
    rw [← unshifted,← unshifted,h p]
  exact h₁ (by unfold signal; rw [he]; exact h₂)

end
end Curvy.ReturnClasses.Marked
