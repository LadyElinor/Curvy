module

public import Curvy.PrimeWindow.Factorial
public import Curvy.Companions.Primitive

/-! # The same integral walk on the companion lattice

Restrict the rows to divisors and take a single step. Deleting prime
rows removes exactly the radical. This supplies a common local model,
but amplifying the determinant also amplifies its real size.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open ThreeSites ArithmeticFunction Finset Matrix
noncomputable section

theorem divisor_rows {n : ℕ} (hn : 0 < n) : ∏ d ∈ n.divisors, jump d = n := by
  have hp : 0 < ∏ d ∈ n.divisors, jump d := prod_pos (fun d _ => jump_pos d)
  have h : ((∏ d ∈ n.divisors, jump d : ℕ):ℝ) = n := by
    apply Real.log_injOn_pos (by exact_mod_cast hp : (0:ℝ) < ↑(∏ d ∈ n.divisors, jump d))
      (by exact_mod_cast hn : (0:ℝ) < n)
    rw [Nat.cast_prod,Real.log_prod (fun d _ => Nat.cast_ne_zero.mpr (jump_pos d).ne')]
    simp only [jump_log,vonMangoldt_sum]
  exact_mod_cast h

theorem prime_rows (n : ℕ) : ∏ p ∈ n.primeFactors, jump p = radical n := by
  apply prod_congr rfl
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1
  simp [jump,h.isPrimePow,h.minFac_eq]

variable (t : Triple)

def repeatedRows := t.N.divisors \ t.N.primeFactors

theorem repeated_product : ∏ d ∈ repeatedRows t, jump d = t.M := by
  have h : t.N.primeFactors ⊆ t.N.divisors := fun _ hp =>
    Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2
  apply Nat.mul_left_cancel t.D_pos
  rw [t.factor,Triple.D,← prime_rows,mul_comm,repeatedRows,prod_sdiff h,divisor_rows t.hN]

theorem repeated_det (u : ℕ → ℕ) :
    (experiment (repeatedRows t) (fun _ => 1) u).det = t.M := by
  rw [experiment_det]
  simp only [pow_one,repeated_product]

def pair (x y : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![t.a,x;t.b,y]

theorem pair_det {x y r : ℕ} (he : t.a*y = t.b*x + r) : (pair t x y).det = r := by
  have h : (t.a:ℤ)*y = t.b*x + r := by exact_mod_cast he
  simp [pair,Matrix.det_fin_two,h,mul_comm (x:ℤ)]

theorem detects {x y r : ℕ} (he : t.a*y = t.b*x + r) (u : ℕ → ℕ) :
    (experiment (repeatedRows t) (fun _ => 1) u).det ∣ (pair t x y).det ↔
      t.reuses x y := by
  rw [repeated_det,pair_det t he,t.determinant_iff he,Int.natCast_dvd_natCast]

/-- Exact minimum over primitive companions, attained simultaneously
at every amplification. -/
theorem powered_minimum (k : ℕ) :
    IsLeast {r : ℕ | ∃ x y : ℕ, t.transversal x y ∧ Nat.Coprime x y ∧
      ((pair t x y)^k).det.natAbs = r} (t.M ^ k) := by
  obtain ⟨x,y,h,hc,_,he⟩ := t.primitive_spectrum t.M_pos (dvd_refl _)
  refine ⟨⟨x,y,h,hc,?_⟩,?_⟩
  · rw [Matrix.det_pow,pair_det t he,← Nat.cast_pow,Int.natAbs_natCast]
  · rintro _ ⟨a,b,⟨_,_,hr,hl⟩,_,rfl⟩
    obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le hl.le
    rw [Matrix.det_pow,pair_det t er,← Nat.cast_pow,Int.natAbs_natCast]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < r)
      ((t.determinant_iff er).mp hr)) k

/-- Once the real comparison is scaled by the same power, the target
is exactly the original height inequality, including its constant. -/
theorem powered_iff (k : ℕ) (hk : 0 < k) (ε C : ℝ) (hC : 0 ≤ C) :
    (∃ x y : ℕ, t.transversal x y ∧ Nat.Coprime x y ∧
      (((pair t x y)^k).det.natAbs : ℝ) ≤ ((C * (t.D:ℝ)^ε) * (t.a*t.b:ℝ)) ^ k) ↔
      (t.c:ℝ) ≤ C * (t.D:ℝ)^(1+ε) := by
  have hab : (0:ℝ) < t.a*t.b := by exact_mod_cast Nat.mul_pos t.ha t.hb
  have hb : 0 ≤ (C * (t.D:ℝ)^ε) * (t.a*t.b:ℝ) := by positivity
  rw [t.scale_iff,t.step_eq,div_le_iff₀ hab,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg t.M) hb hk.ne',← Nat.cast_pow]
  obtain ⟨⟨x,y,h,hc,he⟩,hmin⟩ := powered_minimum t k
  constructor
  · rintro ⟨a,b,ha,hb',hu⟩
    exact (Nat.cast_le.mpr (hmin ⟨a,b,ha,hb',rfl⟩)).trans hu
  · intro hu
    exact ⟨x,y,h,hc,by rwa [he]⟩

end
end Curvy.PrimeWindow
