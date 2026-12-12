module

public import Curvy.VerticalComparison
public import Mathlib.LinearAlgebra.Trace

/-! # Half-density pullback on finite residue rings -/

@[expose] public section
namespace Curvy.Geometry
open Contour SpectralTests Complex
open scoped ContDiff
noncomputable section

variable (p : ℕ) [NeZero p] (d : ℕ)

abbrev Cell (p d : ℕ) := ZMod (p^d)

def pull : Matrix (Cell p d) (Cell p d) ℝ :=
  Matrix.of fun i j => if (p : Cell p d) * i = j then 1 else 0

theorem iterate_pull (m : ℕ) (i j : Cell p d) :
    (pull p d ^ m) i j = if (p : Cell p d)^m * i = j then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, show ∀ j, pull p d i j =
      (if (p : Cell p d) * i = j then 1 else 0) from fun _ => rfl]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, pow_succ, mul_assoc]

omit [NeZero p] in
theorem fixed_cell (m : ℕ) (i : Cell p d) :
    (p : Cell p d)^(m+1) * i = i ↔ i = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have hi (k : ℕ) : ((p : Cell p d)^(m+1))^k * i = i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, ih]
  have hz : (p : Cell p d)^d = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have he := hi d
  rw [← pow_mul, Nat.mul_comm (m+1), pow_mul, hz, zero_pow (Nat.succ_ne_zero m), zero_mul] at he
  exact he.symm

theorem pull_trace (m : ℕ) : (pull p d ^ (m+1)).trace = 1 := by
  simp [Matrix.trace, Matrix.diag_apply, iterate_pull, fixed_cell]

def transfer := Real.sqrt ((Fintype.card (Cell p d) : ℝ) /
    Fintype.card (Cell p (d+1))) • pull p d

theorem transfer_trace (m : ℕ) :
    (transfer p d ^ (m+1)).trace = 1 / Real.sqrt ((p : ℝ)^(m+1)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have he : Real.sqrt ((p : ℝ)^(m+1)) = Real.sqrt p ^ (m+1) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hp.le]
  rw [transfer, smul_pow, Matrix.trace_smul, pull_trace, smul_eq_mul, mul_one, he]
  simp only [Cell, ZMod.card, Nat.cast_pow, pow_succ (p : ℝ) d]
  rw [show (p : ℝ)^d / ((p : ℝ)^d * p) = (p : ℝ)⁻¹ by field_simp,
    Real.sqrt_inv, inv_pow, one_div]

/-- Pullback of observables along reduction intertwines the normalized maps. -/
theorem refinement {e : ℕ} (h : d ≤ e) (f : Cell p d → ℝ) (i : Cell p e) :
    let π := ZMod.castHom (pow_dvd_pow p h) (Cell p d)
    (transfer p e).mulVec (f ∘ π) i = (transfer p d).mulVec f (π i) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have act (k : ℕ) (g : Cell p k → ℝ) (x : Cell p k) :
      (transfer p k).mulVec g x = Real.sqrt ((p : ℝ)⁻¹) * g (↑p * x) := by
    have hr : (Fintype.card (Cell p k) : ℝ) / Fintype.card (Cell p (k+1)) = (p : ℝ)⁻¹ := by
      simp only [Cell, ZMod.card, Nat.cast_pow, Nat.cast_mul, pow_succ]
      field_simp
    rw [transfer, hr, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, pull]
  dsimp only
  rw [act, act, Function.comp_apply, map_mul, map_natCast]

def inflate {e : ℕ} (h : d ≤ e) : Matrix (Cell p e) (Cell p d) ℝ :=
  Matrix.of fun i j => if ZMod.castHom (pow_dvd_pow p h) (Cell p d) i = j then 1 else 0

theorem inflate_apply {e : ℕ} (h : d ≤ e) (f : Cell p d → ℝ) :
    (inflate p d h).mulVec f = f ∘ ZMod.castHom (pow_dvd_pow p h) (Cell p d) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, inflate, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (ZMod.castHom (pow_dvd_pow p h) (Cell p d) i))]
  · simp
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_mul]

theorem forward_square {e : ℕ} (h : d ≤ e) :
    transfer p e * inflate p d h = inflate p d h * transfer p d := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inflate_apply, inflate_apply]
  exact funext (refinement p d h _)

theorem reverse_square {e : ℕ} (h : d ≤ e) :
    (inflate p d h).transpose * (transfer p e).transpose =
      (transfer p d).transpose * (inflate p d h).transpose := by
  simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose (forward_square p d h)

/-- Equal traces do not allow both orientations to use the same connecting map. -/
theorem reverse_obstruction (hp : 1 < p) :
    (transfer p 1).transpose * inflate p 0 (Nat.zero_le 1) ≠
      inflate p 0 (Nat.zero_le 1) * (transfer p 0).transpose := by
  have hz : (p : Cell p 1) = 0 := by
    have := ZMod.natCast_self (p^1)
    rw [Nat.cast_pow, pow_one (p : Cell p 1)] at this
    exact this
  have hn : (1 : Cell p 1) ≠ 0 := by
    have : Fact (1 < p^1) := ⟨by simpa using hp⟩
    exact one_ne_zero
  have ht : Subsingleton (Cell p 0) := by simp only [Cell, pow_zero]; infer_instance
  have ha : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  intro he
  have h : ((transfer p 1).transpose * inflate p 0 (Nat.zero_le 1)) 1 0 =
      (inflate p 0 (Nat.zero_le 1) * (transfer p 0).transpose) 1 0 :=
    congrArg (fun A : Matrix (Cell p 1) (Cell p 0) ℝ => A 1 0) he
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have heq (a b : Cell p 0) : a = b := Subsingleton.elim _ _
  simp only [Matrix.transpose_apply, transfer, Matrix.smul_apply, pull, Matrix.of_apply,
    hz, zero_mul, ite_eq_right hn.symm, smul_eq_mul, mul_zero, zero_mul, Finset.sum_const_zero,
    inflate, ite_eq_left (heq _ _), mul_one, one_mul] at h
  simp [Cell, ZMod.card, Real.sqrt_ne_zero'.mpr ha] at h
  exact Finset.univ_nonempty.ne_empty h

/-- The transpose implements the opposite orientation. The minus sign
chooses odd degree for these finite-place terms. -/
def returnTerm (D : Packet → ℕ) (g : ℝ → ℝ) (r : Packet) : ℝ :=
  let _ : NeZero r.1.val := ⟨r.1.property.ne_zero⟩
  let M := transfer r.1.val (D r) ^ (r.2+1)
  (-Real.log r.1.val) * (M.trace * g (time r) + M.transpose.trace * g (-time r))

theorem return_eq (D : Packet → ℕ) (g : ℝ → ℝ) (r : Packet) :
    returnTerm D g r = packetTerm g r := by
  let _ : NeZero r.1.val := ⟨r.1.property.ne_zero⟩
  unfold returnTerm
  dsimp only
  rw [Matrix.trace_transpose, transfer_trace]
  unfold time packetTerm
  ring

theorem return_sum (D : Packet → ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (he : Function.Even g) :
    HasSum (fun r => (returnTerm D g r : ℂ)) (primeSum g) := by
  simp_rw [return_eq, primeSum, ofReal_tsum]
  exact (prime_integral hg hc he (a := 2) (by norm_num)).summable.hasSum

end
end Curvy.Geometry
