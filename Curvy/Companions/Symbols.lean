module

public import Curvy.Companions.Directions
public import Curvy.Steinberg

/-! # What the normalized Steinberg symbol sees

The two terms of the original sum, divided by c, give a Steinberg pair.
For a minimizing companion the sum bx + M = ay gives another one.
This particular symbol vanishes for every choice of minimizing direction.
-/

@[expose] public section
namespace Curvy.ThreeSites.Triple

private theorem symbol_of_sum {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u + v = w) :
    Steinberg.sym ((u : ℚ) / w) ((v : ℚ) / w) = 0 := by
  have hw : 0 < w := h ▸ Nat.add_pos_left hu _
  apply Steinberg.stein (by positivity) (by positivity)
  rw [← add_div, ← Nat.cast_add, h, div_self (by positivity)]

theorem sum_symbol (t : Triple) :
    Steinberg.sym ((t.a : ℚ) / t.c) ((t.b : ℚ) / t.c) = 0 :=
  symbol_of_sum t.ha t.hb t.add

theorem minimizes.determinant {t : Triple} {x y : ℕ} (h : t.minimizes x y) :
    t.a*y = t.b*x + t.M := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h.1.2.2.2.le
  have e := h.2.2
  rw [t.gap_formula hm, t.step_eq] at e
  have hd : (0:ℝ) < (t.a:ℝ)*t.b := by exact_mod_cast Nat.mul_pos t.ha t.hb
  have eq : m = t.M := by exact_mod_cast (div_left_inj₀ hd.ne').mp e
  exact eq ▸ hm

theorem minimizes.symbol {t : Triple} {x y : ℕ} (h : t.minimizes x y) :
    Steinberg.sym ((t.b:ℚ)*x / (t.a*y)) ((t.M:ℚ) / (t.a*y)) = 0 := by
  simpa only [Nat.cast_mul] using
    symbol_of_sum (Nat.mul_pos t.hb h.1.1) t.M_pos h.determinant.symm

end Curvy.ThreeSites.Triple
