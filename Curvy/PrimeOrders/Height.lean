module

public import Curvy.PrimeOrders.Orders
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! # Arithmetic bounds and the two missing comparisons

We work with positive primitive sums, ordered a ≤ b, a+b=c.
The independent estimates precede the definition of Measurements.
The remaining modules treat the local and global estimates of the
Beal manuscript as explicit inputs. All finite decimals are exact.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ThreeSites Real
noncomputable section

def Full (k N : ℕ) : Prop := ∀ p ∈ N.primeFactors, k ≤ N.factorization p
def Clean (N : ℕ) : Prop := ∀ p ∈ N.primeFactors, p ≠ 3 → 4 ≤ N.factorization p

theorem full_power {n m k : ℕ} (h : k ≤ m) : Full k (n^m) := by
  intro p hp
  have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he ⊢
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left he))

theorem clean_power {n m : ℕ} (h : 4 ≤ m) : Clean (n^m) :=
  fun p hp _ => full_power h p hp

theorem clean_zero {N : ℕ} (hn : N ≠ 0) (h : Clean N) : σ N = 0 := by
  by_contra h'
  obtain ⟨p,hp,h5,_,he⟩ := witness hn (lt_of_le_of_ne (σ_bounds hn).1 (Ne.symm h'))
  have hd : p ∣ N := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
  have := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩) (by omega)
  omega

variable (t : Triple)

/-- The order-three support is dense enough for a direct estimate.
No fullness or spectral comparison enters this result. -/
theorem dense (h : t.N ≤ P t.N ^ 8) : t.c ≤ P t.N ^ 4 := by
  have ha := t.ha
  have hb := t.hb
  have h₁ : t.c ≤ t.a*t.b+1 := by
    rw [← t.add]
    have h₀ := Nat.mul_le_mul_right (t.b-1) ha
    change 1*(t.b-1) ≤ _ at h₀
    rw [one_mul,Nat.mul_sub_left_distrib,mul_one] at h₀
    have : t.a ≤ t.a*t.b := Nat.le_mul_of_pos_right t.a hb
    omega
  by_contra! h₂
  have h₃ : P t.N ^ 4 ≤ t.a*t.b := by omega
  have hp := P_pos t.hN.ne'
  have h₄ := Nat.mul_lt_mul_of_pos_left h₂ (pow_pos hp 4)
  rw [show 8 = 4+4 by decide, pow_add] at h
  exact h₄.not_ge (le_trans (Nat.mul_le_mul_right _ h₃) h)

def ratio : ℝ := (t.a : ℝ)/t.c

theorem ratio_bounds (hs : t.a ≤ t.b) : 0 < ratio t ∧ ratio t ≤ 1/2 := by
  have hc := t.hc
  have ha := t.ha
  refine ⟨by unfold ratio; positivity, (div_le_iff₀ (by positivity : (0:ℝ)<t.c)).mpr ?_⟩
  rw [← t.add,Nat.cast_add]
  linarith [show (t.a:ℝ) ≤ t.b by exact_mod_cast hs]

theorem log_a : L t.a = t.H + log (ratio t) := by
  have ha := t.ha
  have hc := t.hc
  rw [ratio,log_div (by positivity) (by positivity),Triple.H,L,L]
  ring

theorem log_b : L t.b = t.H + log (1-ratio t) := by
  have hb := t.hb
  have hc := t.hc
  have he : 1-ratio t = (t.b : ℝ)/t.c := by
    have hs : (t.a:ℝ)+t.b = t.c := by exact_mod_cast t.add
    unfold ratio
    field_simp
    linarith
  rw [he,log_div (by positivity) (by positivity),Triple.H,L,L]
  ring

def saving (n : ℕ) : ℝ := if 2 ∣ n then 0.0945 else 0

theorem savings : saving t.a + saving t.b + saving t.c = 0.0945 := by
  have h := t.add
  have h' : ¬ (2 ∣ t.a ∧ 2 ∣ t.b) := fun he =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,he.1,he.2⟩) t.cop
  unfold saving
  split_ifs <;> first | norm_num1; done | omega

theorem saving_nonneg (n : ℕ) : 0 ≤ saving n := by unfold saving; split <;> norm_num

/-- The rational D reading in §7. K includes both place corrections. -/
def Dread (H : ℝ) (B C : ℕ) (K : ℝ) : Prop :=
  0.12199*L B + 0.05112*L C - 0.02210*σ B - 0.00910*σ C < H/6+K

def Both (H : ℝ) (B C : ℕ) (K : ℝ) : Prop :=
  ∃ r s : ℝ, Dread H B C r ∧ Dread H C B s ∧ r+s ≤ 2*K

/-- Measuring the term T on X. Its rate drops by 0.00720 on exact order three. -/
def Xread (H S : ℝ) (T : ℕ) (K : ℝ) : Prop :=
  0.10729*L T - H/12 < (S-σ T)/24 + 0.00720*σ T + K

/-- Estimates shared by the ordinary and the refined final reading.
These are hypotheses beyond the fibre counts and finite residue model. -/
structure OtherReadings : Prop where
  xa : Xread t.H (σ t.N) t.a (0.6757 - saving t.a)
  xb : Xread t.H (σ t.N) t.b (0.6757 - saving t.b)
  near : ratio t ≤ 0.455 → Both t.H t.b t.c (0.309 - 0.072)
  small : ratio t ≤ 1/6 → Both t.H t.b t.c
    (0.277 - if 2 ∣ t.a then 0.096 else 0.072)
  sharpD : Clean t.b → Clean t.c → Dread t.H t.c t.b (0.313 - 0.0948)
  sharpB : Clean t.a → Clean t.c → Xread t.H (σ t.N) t.b (0.368 + 0.224)
  sharpC : Clean t.a → Clean t.b → Xread t.H (σ t.N) t.c (0.368 + 0.224)

structure Measurements : Prop extends OtherReadings t where
  xc : Xread t.H (σ t.N) t.c (0.6785 - saving t.c)

def ThreeFull : Prop := Full 3 t.a ∧ Full 3 t.b ∧ Full 3 t.c

/-- The unresolved comparison is needed only on the stated arithmetic domain. -/
def Comparison : Prop :=
  ∀ s : Triple, s.a ≤ s.b → ThreeFull s → Measurements s

theorem Both.sum {B C : ℕ} {H K : ℝ} (h : Both H B C K) :
    0.17311*(L B+L C) - 0.0312*(σ B+σ C) < H/3 + 2*K := by
  obtain ⟨r,s,h₁,h₂,h₃⟩ := h
  unfold Dread at *
  linarith

end
end Curvy.PrimeOrders
