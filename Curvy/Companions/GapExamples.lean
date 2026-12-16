module

public import Curvy.Companions.SharpGap
import Mathlib.Tactic.Simproc.Factors

/-! # Exact optima for two records, two controls and a sharp six-label example -/

@[expose] public section
namespace Curvy.Companions.GapExamples
open ThreeSites
noncomputable section

def benchmark : Chain := ⟨1,63,17,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩

def flexible : Chain := ⟨1,31,3,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩

def repeated : Chain := ⟨1,31,1,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩

theorem benchmark_minima : benchmark.minima = ⟨96,24,864,216⟩ := by
  norm_num [Chain.minima, layers, Chain.abSum, Chain.bdSum, Chain.cdSum, Chain.aeSum,
    benchmark, layer, radical, Nat.primeFactors]

theorem flexible_minima : flexible.minima = ⟨16,1,16,1⟩ := by
  norm_num [Chain.minima, layers, Chain.abSum, Chain.bdSum, Chain.cdSum, Chain.aeSum,
    flexible, layer, radical, Nat.primeFactors]

theorem repeated_minima : repeated.minima = ⟨16,16,16,16⟩ := by
  norm_num [Chain.minima, layers, Chain.abSum, Chain.bdSum, Chain.cdSum, Chain.aeSum,
    repeated, layer, radical, Nat.primeFactors]

private theorem from_witness (q : Chain) (m : Profile) (x y z : ℕ) (s : ℕ)
    (hp : m.positive) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : q.realizes m x y z) (hprim : primitive x y z)
    (ha : q.minima.u ∣ m.u ∧ q.minima.v ∣ m.v ∧ q.minima.w ∣ m.w ∧ q.minima.t ∣ m.t)
    (hs : q.d*m.u + q.a*m.v = s) : (s : ℝ) / (q.a*q.b*q.d : ℕ) ∈ q.gaps :=
  ⟨m,x,y,z,hp,hx,hy,hz,h,h.reuse_iff.mpr ha,hprim,by rw [q.span_formula h, hs]⟩

theorem witness_63 :
    benchmark.sixDistinct ∧ benchmark.realizes ⟨96,5928,6048,216⟩ 1 159 137 ∧
    benchmark.reuses 1 159 137 ∧ primitive 1 159 137 := by
  have h : benchmark.realizes ⟨96,5928,6048,216⟩ 1 159 137 := by
    unfold Chain.realizes
    decide
  refine ⟨by unfold Chain.sixDistinct; decide,h,h.reuse_iff.mpr ?_,by unfold primitive; decide⟩
  change benchmark.minima.u ∣ 96 ∧ benchmark.minima.v ∣ 5928 ∧
    benchmark.minima.w ∣ 6048 ∧ benchmark.minima.t ∣ 216
  rw [benchmark_minima]
  decide

theorem gap_63 : benchmark.gap = 120/17 := by
  have att : (7560 : ℝ) / (benchmark.a*benchmark.b*benchmark.d : ℕ) ∈ benchmark.gaps := by
    have h := witness_63
    exact ⟨_,1,159,137,by unfold Profile.positive; decide,by decide,by decide,by decide,
      h.2.1,h.2.2.1,h.2.2.2,by norm_num [Chain.span, benchmark]⟩
  have eq := benchmark.certificate (s := 7560) (by simpa using att)
  suffices h : benchmark.gap = ((7560 : ℕ) : ℝ) / (benchmark.a*benchmark.b*benchmark.d : ℕ) by
    rw [h]
    norm_num [benchmark]
  apply eq
  intro k l hk hl he
  have hr := (benchmark.reduction k l).mpr he.1 |>.2
  rw [benchmark_minima] at hr
  rw [Chain.score,benchmark_minima]
  change 63*216 ∣ 80*(k*96) + 1*(l*24) at hr
  change 7560 ≤ 17*(k*96) + 1*(l*24)
  by_contra! h
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> omega

theorem gap_31 : flexible.gap = 2/3 := by
  have att := from_witness flexible ⟨16,14,16,18⟩ 1 47 5 62
    (by unfold Profile.positive; decide) (by decide) (by decide) (by decide)
    (by unfold Chain.realizes; decide) (by unfold primitive; decide)
    (by rw [flexible_minima]; decide) rfl
  suffices h : flexible.gap = ((62 : ℕ) : ℝ) / (flexible.a*flexible.b*flexible.d : ℕ) by
    rw [h]
    norm_num [flexible]
  apply flexible.certificate att
  intro k l hk hl he
  have hd := ((flexible.reduction k l).mpr he.1).1
  rw [flexible_minima] at hd
  rw [Chain.score,flexible_minima]
  change 31*16 ∣ 3*(k*16) + 32*(l*1) at hd
  change 62 ≤ 3*(k*16) + 1*(l*1)
  by_cases hk1 : k = 1
  · subst k
    omega
  · omega

theorem gap_repeated : repeated.gap = 16 := by
  have att := from_witness repeated ⟨16,480,496,32⟩ 1 47 17 496
    (by unfold Profile.positive; decide) (by decide) (by decide) (by decide)
    (by unfold Chain.realizes; decide) (by unfold primitive; decide)
    (by rw [repeated_minima]; decide) rfl
  suffices h : repeated.gap = ((496 : ℕ) : ℝ) / (repeated.a*repeated.b*repeated.d : ℕ) by
    rw [h]
    norm_num [repeated]
  apply repeated.certificate att
  intro k l hk hl he
  have hd := ((repeated.reduction k l).mpr he.1).1
  rw [repeated_minima] at hd
  rw [Chain.score,repeated_minima]
  change 31*16 ∣ 1*(k*16) + 32*(l*16) at hd
  change 496 ≤ 1*(k*16) + 1*(l*16)
  have h : 496 ∣ 16*k + 16*l := (Nat.dvd_add_left (dvd_mul_right 496 l)).mp (by
    convert hd using 1
    ring)
  have := Nat.le_of_dvd (by omega : 0 < 16*k+16*l) h
  omega

/-- Here t=8, the two intermediate sums are 65 and 17, and the total is 81. -/
theorem gap_81 : (Distinct.chain 1).gap = 5/2 := by
  have h : (Distinct.chain 1).gap = ((Distinct.scale 1 : ℝ)+2)/4 := by
    apply (Distinct.equality_iff 1).mpr
    change Squarefree (65:ℕ) ∧ Squarefree (17:ℕ)
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide),
      Nat.squarefree_iff_nodup_primeFactorsList (by decide)]
    simp
  rw [h]
  norm_num [Distinct.scale]

/-- Largest minimum found in the exact sweep through total 256. -/
def record : Chain := ⟨7,121,41,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩

theorem record_minima : record.minima = ⟨704,297,832,351⟩ := by
  norm_num [Chain.minima, layers, Chain.abSum, Chain.bdSum, Chain.cdSum, Chain.aeSum,
    record, layer, radical, Nat.primeFactors]

/-- For this record, the common parity condition forces an extra factor of two. -/
private theorem combine {k l : ℕ} (hc : 143 ∣ 41*k+54*l)
    (hp : (k*704)%2 = (l*297)%2) : 286 ∣ 14*k+l := by
  have h143 : 143 ∣ 14*k+l := by
    apply (show Nat.Coprime 143 54 by decide).dvd_of_dvd_mul_left
    rw [show 54*(14*k+l) = 41*k+54*l + 143*(5*k) by ring]
    exact dvd_add hc (dvd_mul_right _ _)
  have hl : 2 ∣ l := by
    rw [Nat.mul_mod, Nat.mul_mod l, show 704%2 = 0 by decide,
      show 297%2 = 1 by decide, mul_zero, mul_one, Nat.mod_mod, Nat.zero_mod] at hp
    exact Nat.dvd_of_mod_eq_zero hp.symm
  have even : 2 ∣ 14*k+l := dvd_add (dvd_mul_of_dvd_left (by decide) _) hl
  exact (show Nat.Coprime 2 143 by decide).mul_dvd_of_dvd_of_dvd even h143

theorem record_coefficients : record.modulus = 143 ∧ record.α = 41 ∧ record.β = 54 := by
  norm_num [Chain.modulus, Chain.α, Chain.β, record, layer, radical, Nat.primeFactors]

private theorem inner_parity {q : Chain} {k l : ℕ} (h : q.test k l) :
    (k*q.minima.u)%2 = (l*q.minima.v)%2 := h.2.1

theorem record_levels {k l : ℕ} (h : record.test k l) : 286 ∣ 14*k+l := by
  apply combine
  · have hc := h.1
    obtain ⟨hp,ha,hb⟩ := record_coefficients
    rw [hp,ha,hb] at hc
    exact hc
  · have hp := inner_parity h
    rw [record_minima] at hp
    exact hp

theorem gap_169 : record.sixDistinct ∧ record.gap = 4874/287 := by
  refine ⟨by unfold Chain.sixDistinct; decide,?_⟩
  have att := from_witness record ⟨14080,1782,6656,18954⟩ 79 3377 1159 589754
    (by unfold Profile.positive; decide) (by decide) (by decide) (by decide)
    (by unfold Chain.realizes; decide) (by unfold primitive; decide)
    (by rw [record_minima]; decide) rfl
  suffices h : record.gap = ((589754 : ℕ) : ℝ) / (record.a*record.b*record.d : ℕ) by
    rw [h]
    norm_num [record]
  apply record.certificate att
  intro k l hk hl he
  have := Nat.le_of_dvd (by omega : 0 < 14*k+l) (record_levels he)
  rw [Chain.score, record_minima]
  change 589754 ≤ 41*(k*704) + 7*(l*297)
  by_cases h : k ≤ 20 <;> omega

end
end Curvy.Companions.GapExamples
