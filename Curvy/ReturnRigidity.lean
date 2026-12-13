module

public import Curvy.SpectralSupport

/-! # Comparing finite traces with repeated eigenvalues

Use a common finite set of possible nonzero bases. Positive moments
recover the sum of the coefficients at each base. For ordinary traces
these sums are multiplicities. For signed traces they may cancel.
-/

@[expose] public section
namespace Curvy.SpectralSupport
noncomputable section

open Finset

/-- The first `s.card` positive moments determine all nonzero modes.
One can pad the smaller expansion by zero coefficients. -/
theorem return_rigidity {s : Finset ℂ} {c d : ℂ → ℂ}
    (h : ∀ m, 0 < m → m ≤ s.card → moment s c m = moment s d m)
    {a : ℂ} (ha : a ∈ s) (ha0 : a ≠ 0) : c a = d a := by
  have hz (m : ℕ) (lo : 1 ≤ m) (hi : m < 1 + s.card) :
      ‖moment s (fun z => c z - d z) m‖ ≤ 0 * (1 : ℝ) ^ m := by
    have he := h m lo (by omega)
    unfold moment at *
    simp only [sub_mul, sum_sub_distrib, he, sub_self, norm_zero, zero_mul, le_refl]
  have hw := window_bound ha le_rfl zero_le_one 1 hz
  rw [zero_mul, zero_mul] at hw
  by_contra hne
  exact (not_lt_of_ge hw) (mul_pos
    (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (pow_pos (norm_pos_iff.mpr ha0) _))
    (prod_pos fun b hb => norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)))

variable {ι κ : Type*}

/-- Net coefficient at a single eigenvalue, including all repetitions. -/
def grouped (I : Finset ι) (x w : ι → ℂ) (a : ℂ) : ℂ :=
  ∑ i ∈ I with x i = a, w i

/-- A cover of the nonzero bases suffices for positive returns. -/
theorem moment_grouped {I : Finset ι} {x : ι → ℂ} {s : Finset ℂ}
    (hs : ∀ i ∈ I, x i ≠ 0 → x i ∈ s) (w : ι → ℂ) {m : ℕ} (hm : 0 < m) :
    moment s (grouped I x w) m = ∑ i ∈ I, w i * x i ^ m := by
  calc
    _ = moment (insert 0 s) (grouped I x w) m := by
      by_cases h : (0 : ℂ) ∈ s
      · rw [insert_eq_of_mem h]
      · simp [moment, sum_insert h, zero_pow hm.ne']
    _ = ∑ a ∈ insert (0 : ℂ) s, ∑ i ∈ I with x i = a, w i * x i ^ m := by
      apply sum_congr rfl
      intro a _
      rw [grouped, sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise_of_maps_to (fun i hi =>
      mem_insert.mpr (or_iff_not_imp_left.mpr (hs i hi))) _

/-- Transfer a growth estimate for an independently given sequence to
an indexed expansion and use its absolute mass at the first return.
The constant `C` disappears, even when there are repeated bases. -/
theorem trace_comparison {I : Finset ι} {x w : ι → ℂ} {T : ℕ → ℂ} {C R M : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (growth : ∀ m, 0 < m → ‖T m‖ ≤ C * R ^ m)
    (expansion : ∀ m, 0 < m → T m = ∑ i ∈ I, w i * x i ^ m)
    (mass : ∑ i ∈ I, ‖w i‖ ≤ M) :
    (∀ a ∈ I.image x, grouped I x w a ≠ 0 → ‖a‖ ≤ R) ∧ ‖T 1‖ ≤ M * R := by
  have cover : ∀ i ∈ I, x i ≠ 0 → x i ∈ I.image x :=
    fun i hi _ => mem_image_of_mem x hi
  have same (m : ℕ) (hm : 0 < m) :
      T m = moment (I.image x) (grouped I x w) m :=
    (expansion m hm).trans (moment_grouped cover w hm).symm
  have bound (m : ℕ) (hm : 0 < m) :
      ‖moment (I.image x) (grouped I x w) m‖ ≤ C * R ^ m := by
    rw [← same m hm]
    exact growth m hm
  refine ⟨fun _ ha hc => spectral_support hC hR bound ha hc, ?_⟩
  rw [same 1 one_pos]
  apply (first_return_bound hC hR bound).trans
  apply mul_le_mul_of_nonneg_right _ hR.le
  calc
    _ ≤ ∑ a ∈ I.image x, ∑ i ∈ I with x i = a, ‖w i‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ i ∈ I, ‖w i‖ :=
      sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem x hi) _
    _ ≤ M := mass

/-- Two unrelated index sets may describe the same returns. A bound on
the size of their combined support supplies a sufficient sample count. -/
theorem compare_traces {I : Finset ι} {J : Finset κ} {x w : ι → ℂ} {y v : κ → ℂ}
    {s : Finset ℂ} (hx : ∀ i ∈ I, x i ≠ 0 → x i ∈ s)
    (hy : ∀ j ∈ J, y j ≠ 0 → y j ∈ s)
    (h : ∀ m : ℕ, 0 < m → m ≤ s.card →
      (∑ i ∈ I, w i * x i ^ m) = ∑ j ∈ J, v j * y j ^ m)
    {a : ℂ} (ha : a ∈ s) (ha0 : a ≠ 0) :
    grouped I x w a = grouped J y v a := by
  apply return_rigidity _ ha ha0
  intro m hm hcard
  rw [moment_grouped hx w hm, moment_grouped hy v hm, h m hm hcard]

/-- For unit weights the grouped coefficients count occurrences. -/
theorem multiplicity_eq {I : Finset ι} {J : Finset κ} {x : ι → ℂ} {y : κ → ℂ}
    {s : Finset ℂ} (hx : ∀ i ∈ I, x i ≠ 0 → x i ∈ s)
    (hy : ∀ j ∈ J, y j ≠ 0 → y j ∈ s)
    (h : ∀ m : ℕ, 0 < m → m ≤ s.card →
      (∑ i ∈ I, x i ^ m) = ∑ j ∈ J, y j ^ m)
    {a : ℂ} (ha : a ∈ s) (ha0 : a ≠ 0) :
    (I.filter fun i => x i = a).card = (J.filter fun j => y j = a).card := by
  have he := compare_traces (w := fun _ => 1) (v := fun _ => 1)
    hx hy (by simpa using h) ha ha0
  simpa [grouped] using he

/-- Even signed sums with integral coefficients can conceal a growing
mode at the first two positive returns. -/
theorem two_returns_insufficient :
    let A := fun m : ℕ => (1/2 : ℂ) ^ m
    let B := fun m : ℕ => A m + (3 : ℂ)^m - 3 * 2^m + 3 * 1^m
    B 1 = A 1 ∧ B 2 = A 2 ∧ A 3 = 1/8 ∧ B 3 = 49/8 ∧ B 3 ≠ A 3 := by
  norm_num

end
end Curvy.SpectralSupport
