module

public import Curvy.Companions.Reuse

/-! Distinguish M / D from the normalized gap M / (ab). -/
@[expose] public section
namespace Curvy.ThreeSites.Triple
noncomputable section

def powers (n : ℕ) : Triple where
  a := 2^n
  b := 3^n
  c := 2^n + 3^n
  ha := by positivity
  hb := by positivity
  add := rfl
  cop := Nat.Coprime.pow n n (by decide : Nat.Coprime 2 3)

lemma powers_rad {n : ℕ} (hn : 0 < n) :
    (powers n).D ≤ 6 * (powers n).c := by
  have hc := (powers n).hc
  have he : (powers n).N = 6^n * (powers n).c := by
    change 2^n * 3^n * _ = _
    rw [← mul_pow, show (2:ℕ)*3=6 by decide]
  have hs : (powers n).N.primeFactors = (6 * (powers n).c).primeFactors := by
    rw [he, Nat.primeFactors_mul (by positivity) hc.ne', Nat.primeFactors_pow _ hn.ne',
      Nat.primeFactors_mul (by decide) hc.ne']
  unfold D radical
  rw [hs]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

/-- Even on exact primitive sums, M/D grows at least as fast as 2^n/72. -/
theorem powers_lower {n : ℕ} (hn : 0 < n) :
    2^n * (powers n).D ≤ 72 * (powers n).M := by
  let t := powers n
  have hb : t.c ≤ 2 * 3^n := by
    change 2^n + 3^n ≤ _
    have hh : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
    omega
  apply (Nat.mul_le_mul_left_iff t.D_pos).mp
  change t.D * (2^n * t.D) ≤ t.D * (72 * t.M)
  calc
    _ = 2^n * (t.D * t.D) := by ring
    _ ≤ 2^n * ((6*t.c)*(6*t.c)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (powers_rad hn) (powers_rad hn))
    _ = 36 * 2^n * t.c * t.c := by ring
    _ ≤ 36 * 2^n * t.c * (2 * 3^n) := Nat.mul_le_mul_left _ hb
    _ = 72 * t.N := by
      change _ = 72 * (2^n * 3^n * t.c)
      ring
    _ = _ := by rw [← t.factor]; ring

theorem residual_ratio_unbounded (K : ℕ) : ∃ t : Triple, K * t.D < t.M := by
  let n := 72*K+1
  have hn : 0 < n := by unfold n; omega
  refine ⟨powers n, (Nat.mul_lt_mul_left (by decide : 0 < 72)).mp ?_⟩
  rw [← mul_assoc]
  have h : 72*K < 2^n := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (powers n).D_pos) (powers_lower hn)

end
end Curvy.ThreeSites.Triple
