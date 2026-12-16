module

public import Curvy.Jet.Sharp
public import Curvy.Jet.Oscillation

/-! # A linear obstruction to simultaneous integer readings

The upper bound comes from the least positive residue. For 1+n=n+1 the
gap divided by n+1 is a difference of rates modulo one. A large jump
therefore excludes small gaps of either sign, even without peak conditions.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open ThreeSites

theorem divisor {t : Triple} {m : ℕ} (hr : residue t m) :
    m.gcd t.N = t.M * correction t.N := by
  have e := (determinant_gcd t hr).trans (companion_product t)
  exact_mod_cast e

/-- There is always a positive sharp companion with gap at most c. -/
theorem upper (t : Triple) :
    ∃ x y, sharpTriple t x y ∧ t.transversal x y ∧ t.gap x y ≤ t.c := by
  obtain ⟨m,hm,hle,hr,_⟩ := least_residue t
  obtain ⟨x,y,hx,_,hy,hs,he⟩ := (sharp_spectrum t hm).mpr hr
  have hd : t.M ∣ m := dvd_trans (dvd_mul_right _ (correction t.N))
    ((divisor hr) ▸ Nat.gcd_dvd_left m t.N)
  refine ⟨x,y,hs,⟨hx,hy,(t.determinant_iff he).mpr hd,by omega⟩,?_⟩
  rw [t.gap_formula he, div_le_iff₀ (by exact_mod_cast Nat.mul_pos t.ha t.hb), mul_comm]
  exact_mod_cast hle

def consecutive (n : ℕ) (hn : 0 < n) : Triple :=
  ⟨1,n,n+1,by decide,hn,Nat.add_comm 1 n,Nat.coprime_one_left _⟩

private theorem rate_shift {n h : ℕ} (hn : 0 < n) (hs : shared n h) :
    ∃ z : ℤ, rate n = (h : ℝ) / n + z := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp ((shared_iff hn.ne').mp hs)
  have he : (slope n : ℝ) - h = n*(z:ℝ) := by exact_mod_cast hz
  refine ⟨z,?_⟩
  rw [rate_eq, ← sub_eq_iff_eq_add', ← sub_div, he, mul_div_cancel_left₀ _
    (by exact_mod_cast hn.ne')]

theorem gap_mod_one {n x y : ℕ} (hn : 0 < n) (h : compatible (consecutive n hn) x y) :
    ∃ z : ℤ, rate (n+1) - rate n - z =
      -((consecutive n hn).gap x y / (n+1 : ℝ)) := by
  obtain ⟨u,hu⟩ := rate_shift hn h.2.1
  obtain ⟨v,hv⟩ := rate_shift (Nat.succ_pos n) h.2.2
  refine ⟨v-u,?_⟩
  rw [hv,hu,Int.cast_sub,Nat.cast_add,Nat.cast_succ,Triple.gap,consecutive]
  dsimp only
  rw [Nat.cast_one]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem gap_of_jump (n : ℕ) (hn : 0 < n) (h : ¬ quiet n) {x y : ℕ}
    (hx : compatible (consecutive n hn) x y) :
    ((n : ℝ)+1)/1000 < |(consecutive n hn).gap x y| := by
  obtain ⟨z,hz⟩ := gap_mod_one hn hx
  by_contra! hle
  apply h
  refine ⟨z, ?_⟩
  rw [hz, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1),
    div_le_iff₀ (by positivity)]
  linarith

/-- More than L distinct positive left endpoints below 9216 L have this
obstruction. The sharp upper companion witnesses nonemptiness at each. -/
theorem many_linear_gaps (L : ℕ) (hL : 0 < L) :
    ∃ s : Finset ℕ, L < s.card ∧ ∀ n ∈ s, n < 9216*L ∧ ∃ hn : 0 < n,
      let t := consecutive n hn
      (∃ x y, sharpTriple t x y ∧ t.transversal x y ∧ t.gap x y ≤ t.c) ∧
      ∀ x y, compatible t x y → ((n : ℝ)+1)/1000 < |t.gap x y| := by
  classical
  refine ⟨jumps (9216*L), many_jumps L hL, ?_⟩
  intro n hn
  obtain ⟨h0,hq⟩ := Finset.mem_filter.mp hn
  have he : 0 < n := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    apply hq
    exact ⟨0,by norm_num [rate]⟩
  exact ⟨Finset.mem_range.mp h0,he,upper _,fun _ _ => gap_of_jump n he hq⟩

/-- For every L there is an n in [L,9216L] at which every compatible
integer pair has absolute gap above c/1000. The sign is unrestricted. -/
theorem linear_gap (L : ℕ) (hL : 0 < L) :
    ∃ n, L ≤ n ∧ n ≤ 9216*L ∧ ∃ hn : 0 < n,
      ∀ x y, compatible (consecutive n hn) x y →
        ((n : ℝ)+1)/1000 < |(consecutive n hn).gap x y| := by
  obtain ⟨n,hlo,hhi,h⟩ := jump L hL
  have hn := hL.trans_le hlo
  exact ⟨n,hlo,hhi,hn,fun _ _ => gap_of_jump n hn h⟩

/-- Even allowing both signs and dropping the peak requirements cannot
give a uniform fourth-root bound in the radical. -/
theorem no_quarter_power (B : ℝ) (hB : 0 ≤ B) :
    ∃ t : Triple, (∃ x y, sharpTriple t x y ∧ t.transversal x y) ∧
      ∀ x y, compatible t x y → B * (t.D : ℝ) ^ (1/4 : ℝ) < |t.gap x y| := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((1000*B)^2)
  obtain ⟨n,hlo,_,hn,h⟩ := linear_gap L (by exact_mod_cast (sq_nonneg _).trans_lt hL)
  let t := consecutive n hn
  obtain ⟨x,y,hs,ht,_⟩ := upper t
  refine ⟨t,⟨x,y,hs,ht⟩,?_⟩
  have hd : (t.D : ℝ) ≤ ((n : ℝ)+1)^2 := by
    have he : t.D ≤ t.N := Nat.le_of_dvd t.hN t.D_dvd
    have e : t.N = n*(n+1) := by simp [t,consecutive,Triple.N]
    rw [e] at he
    have hn' : (t.D : ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast he
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : (t.D : ℝ)^(1/4 : ℝ) ≤ Real.sqrt ((n : ℝ)+1) := by
    apply le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by norm_num : (0:ℝ) ≤ 1/4))
    rw [← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have hsq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)
  have hl : (L:ℝ) ≤ n := by exact_mod_cast hlo
  have hb : B * Real.sqrt ((n:ℝ)+1) < ((n:ℝ)+1)/1000 := by
    nlinarith [sq_nonneg (1000*B - Real.sqrt ((n:ℝ)+1))]
  exact fun i j hij => (mul_le_mul_of_nonneg_left hr hB).trans_lt (hb.trans (h i j hij))

end Curvy.JetContent
end
