module

public import Curvy.PrimeOrders.Total
public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # What the order estimates would imply for powers

There are three separate inputs to the reduction. The finite Python or
C++ tests are not proofs of the bounded premise. No external theorem
about Beal or Fermat is imported.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ThreeSites

def Power (k n : ℕ) : Prop := ∃ x e : ℕ, k ≤ e ∧ x^e = n
def Cube (n : ℕ) : Prop := ∃ x : ℕ, x^3 = n

theorem Power.full {k n : ℕ} (h : Power k n) : Full k n := by
  obtain ⟨x,e,he,rfl⟩ := h
  exact full_power he

theorem Power.clean {n : ℕ} (h : Power 4 n) : Clean n := fun p hp _ => h.full p hp

theorem Power.cube {n : ℕ} (h : Power 3 n) (no : ¬ Power 4 n) : Cube n := by
  obtain ⟨x,e,he,rfl⟩ := h
  have he' : ¬4 ≤ e := fun hh => no ⟨x,e,hh,rfl⟩
  exact ⟨x,by rw [show e = 3 by omega]⟩

/-- The finite test includes differences as well as sums. -/
def Bounded : Prop :=
  ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w →
    u < 2^57 → v < 2^57 → w < 2^57 → u.Coprime v →
    Power 4 u → Power 4 v → Power 3 w →
    (u+v=w ∨ u+w=v ∨ v+w=u) → False

def TwoCubes : Prop :=
  ∀ t : Triple, Power 3 t.a → Power 3 t.b → Power 3 t.c →
    ((Cube t.a ∧ Cube t.b) ∨ (Cube t.a ∧ Cube t.c) ∨ (Cube t.b ∧ Cube t.c)) → False

theorem ordered_exclusion (cmp : Comparison) (finite : Bounded) (cubes : TwoCubes)
    (t : Triple) (hs : t.a ≤ t.b)
    (ha : Power 3 t.a) (hb : Power 3 t.b) (hc : Power 3 t.c) : False := by
  have read := cmp t hs ⟨ha.full,hb.full,hc.full⟩
  have split : (Power 4 t.a ∧ Power 4 t.b) ∨ (Power 4 t.a ∧ Power 4 t.c) ∨
      (Power 4 t.b ∧ Power 4 t.c) := by
    by_contra! hn
    apply cubes t ha hb hc
    by_cases h : Power 4 t.a
    · exact Or.inr (Or.inr ⟨hb.cube (hn.1 h),hc.cube (hn.2.1 h)⟩)
    by_cases h' : Power 4 t.b
    · exact Or.inr (Or.inl ⟨ha.cube h,hc.cube (hn.2.2 h')⟩)
    exact Or.inl ⟨ha.cube h,hb.cube h'⟩
  rcases split with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · have ht := sharp hs read (Or.inr (Or.inr ⟨x.clean,y.clean⟩))
    exact finite _ _ _ t.ha t.hb t.hc (t.a_le.trans_lt ht) (t.b_le.trans_lt ht)
      ht t.cop x y hc (Or.inl t.add)
  · have ht := sharp hs read (Or.inr (Or.inl ⟨x.clean,y.clean⟩))
    exact finite _ _ _ t.ha t.hc t.hb (t.a_le.trans_lt ht) ht (t.b_le.trans_lt ht)
      t.cop_ac x y hb (Or.inr (Or.inl t.add))
  · have ht := sharp hs read (Or.inl ⟨x.clean,y.clean⟩)
    exact finite _ _ _ t.hb t.hc t.ha (t.b_le.trans_lt ht) ht (t.a_le.trans_lt ht)
      t.cop_bc x y ha (Or.inr (Or.inl ((Nat.add_comm _ _).trans t.add)))

/-- The common prime formulation, with no assumption that the bases are coprime. -/
def Beal : Prop :=
  ∀ a b c i j k : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ i → 3 ≤ j → 3 ≤ k →
    a^i + b^j = c^k → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

theorem beal_of_comparison (cmp : Comparison) (finite : Bounded) (cubes : TwoCubes) :
    Beal := by
  intro a b c i j k ha hb _ hi hj hk h
  by_contra no
  have co : Nat.Coprime (a^i) (b^j) := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have pc : p ∣ c^k := h ▸ dvd_add pa pb
    exact no ⟨p,hp,hp.dvd_of_dvd_pow pa,hp.dvd_of_dvd_pow pb,hp.dvd_of_dvd_pow pc⟩
  rcases le_total (a^i) (b^j) with h'|h'
  · exact ordered_exclusion cmp finite cubes
      ⟨_,_,_,pow_pos ha _,pow_pos hb _,h,co⟩ h' ⟨_,_,hi,rfl⟩ ⟨_,_,hj,rfl⟩ ⟨_,_,hk,rfl⟩
  · exact ordered_exclusion cmp finite cubes
      ⟨_,_,_,pow_pos hb _,pow_pos ha _,(Nat.add_comm _ _).trans h,co.symm⟩ h'
      ⟨_,_,hj,rfl⟩ ⟨_,_,hi,rfl⟩ ⟨_,_,hk,rfl⟩

/-- A primitive equal-exponent solution would give a prime dividing one. -/
theorem fermat_of_beal (h : Beal) : FermatLastTheorem := by
  intro n hn
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hprim hsum
  obtain ⟨p, hp, pa, pb, pc⟩ :=
    h a b c n n n (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      (Nat.pos_of_ne_zero hc) hn hn hn hsum
  have divides : p ∣ Finset.gcd {a, b, c} id := by
    apply Finset.dvd_gcd_iff.mpr
    simp [pa, pb, pc]
  rw [hprim] at divides
  exact hp.ne_one (Nat.dvd_one.mp divides)

end Curvy.PrimeOrders
