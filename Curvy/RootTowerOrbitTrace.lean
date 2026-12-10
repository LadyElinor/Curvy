module

public import Curvy.DyadicResidues
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp

/-! # Finite orbit quotients of a contracting digit return

The quotient projection need only be surjective and intertwine the two returns.
An iterate that collapses all input digits to a fixed vertex also collapses the
quotient. The pushforward of a uniform measure on digits can give unequal orbit
masses. The resulting weighted transpose and its trace are computed below.
-/

@[expose] public section

namespace Curvy.RootTowerOrbitTrace

open Function Matrix

variable {X Y : Type*}

/-- A fixed class in any equivariant quotient must be the class of the vertex. -/
theorem quotient_fixed_iff (f : X → X) (g : Y → Y) (π : X → Y)
    (onto : Surjective π) (comm : Semiconj π f g) (o : X) (fixed : f o = o)
    (N : ℕ) (collapse : ∀ x, f^[N] x = o) (i : Y) :
    g i = i ↔ i = π o := by
  constructor
  · intro hi
    obtain ⟨x, rfl⟩ := onto i
    calc
      π x = g^[N] (π x) := (iterate_fixed hi N).symm
      _ = π (f^[N] x) := (comm.iterate_right N x).symm
      _ = π o := congrArg π (collapse x)
  · rintro rfl
    exact (comm o).symm.trans (congrArg π fixed)

variable [Fintype Y] [DecidableEq Y]

/-- Pullback on quotient indicator functions. -/
def quotientPullback (g : Y → Y) : Matrix Y Y ℝ :=
  fun i j => if g i = j then 1 else 0

/-- The adjoint in the inner product with positive weights w on classes. -/
noncomputable def weightedTranspose (w : Y → ℝ) (A : Matrix Y Y ℝ) : Matrix Y Y ℝ :=
  fun i j => A j i * w j / w i

omit [DecidableEq Y] in
theorem weightedTranspose_pairing (w : Y → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix Y Y ℝ) (u v : Y → ℝ) :
    ∑ i, w i * ((weightedTranspose w A).mulVec u i) * v i =
    ∑ j, w j * u j * (A.mulVec v j) := by
  simp only [Matrix.mulVec, dotProduct, weightedTranspose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hw i).ne']

omit [DecidableEq Y] in
theorem weightedTranspose_trace (w : Y → ℝ) (hw : ∀ i, 0 < w i) (A : Matrix Y Y ℝ) :
    (weightedTranspose w A).trace = A.trace := by
  apply Finset.sum_congr rfl
  intro i _
  change A i i * w i / w i = A i i
  exact mul_div_cancel_right₀ _ (hw i).ne'

/-- Both quotient traces, allowing any pushed orbit masses and a specified
reverse normalization c. The origin of c must be determined on the digit cover. -/
theorem quotient_traces (f : X → X) (g : Y → Y) (π : X → Y)
    (onto : Surjective π) (comm : Semiconj π f g) (o : X) (fixed : f o = o)
    (N : ℕ) (collapse : ∀ x, f^[N] x = o) (w : Y → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ) :
    (quotientPullback g).trace = 1 ∧
      (c • weightedTranspose w (quotientPullback g)).trace = c := by
  have hf : (quotientPullback g).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, quotientPullback,
      quotient_fixed_iff f g π onto comm o fixed N collapse]
  exact ⟨hf, by rw [Matrix.trace_smul, weightedTranspose_trace w hw, hf, smul_eq_mul, mul_one]⟩

variable [Fintype X]

/-- Number of digit labels in a quotient class. Normalizing all these masses by
the total number of labels would leave their ratios unchanged. -/
def orbitMass (π : X → Y) (i : Y) : ℝ :=
  (Finset.univ.filter (fun x => π x = i)).card

omit [Fintype Y] in
theorem orbitMass_pos {π : X → Y} (onto : Surjective π) (i : Y) : 0 < orbitMass π i := by
  obtain ⟨x, hx⟩ := onto i
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)

/-- Average the normalized reverse incidence kernel over the target class i,
applied to the indicator of class j. Each edge is uniquely determined by its
source digit, so the numerator counts source digits in j that land in i. -/
noncomputable def descendedReverse (π : X → Y) (f : X → X) (c : ℝ) : Matrix Y Y ℝ :=
  fun i j => c * ((Finset.univ.filter (fun x => π x = j ∧ π (f x) = i)).card : ℝ) /
    orbitMass π i

omit [Fintype Y] in
theorem descendedReverse_eq (π : X → Y) (f : X → X) (g : Y → Y) (comm : Semiconj π f g)
    (c : ℝ) :
    descendedReverse π f c = c • weightedTranspose (orbitMass π) (quotientPullback g) := by
  ext i j
  by_cases h : g j = i
  · have heq (x : X) : (π x = j ∧ π (f x) = i) ↔ π x = j :=
      ⟨And.left, fun hx => ⟨hx, (comm x).trans (hx ▸ h)⟩⟩
    simp [descendedReverse, weightedTranspose, quotientPullback, orbitMass, heq, h, mul_div_assoc]
  · have heq (x : X) : ¬ (π x = j ∧ π (f x) = i) := by
      rintro ⟨hx, hr⟩
      exact h ((congrArg g hx).symm.trans ((comm x).symm.trans hr))
    simp [descendedReverse, weightedTranspose, quotientPullback, heq, h]

/-- Conditional averaging over quotient classes preserves the computed signed
trace even when their cardinalities differ. -/
theorem descended_traces (f : X → X) (g : Y → Y) (π : X → Y)
    (onto : Surjective π) (comm : Semiconj π f g) (o : X) (fixed : f o = o)
    (N : ℕ) (collapse : ∀ x, f^[N] x = o) (c : ℝ) :
    (quotientPullback g).trace = 1 ∧ (descendedReverse π f c).trace = c := by
  rw [descendedReverse_eq π f g comm]
  exact quotient_traces f g π onto comm o fixed N collapse (orbitMass π) (orbitMass_pos onto) c

abbrev PairDigit (n : ℕ) := ZMod (2^n) × ZMod (2^n)

/-- The signed computations use the m-fold positive doubling on both dyadic digits. -/
def pairStep (n m : ℕ) (x : PairDigit n) : PairDigit n :=
  (2^m * x.1, 2^m * x.2)

private theorem pairStep_collapse (n m : ℕ) (hm : 0 < m) (x : PairDigit n) :
    (pairStep n m)^[n] x = 0 := by
  have hiter (r : ℕ) (z : PairDigit n) : (pairStep n m)^[r] z =
      (((2 : ZMod (2^n))^m)^r * z.1, ((2 : ZMod (2^n))^m)^r * z.2) := by
    induction r generalizing z with
    | zero => simp
    | succ r ih => rw [iterate_succ_apply, ih]; simp [pairStep, pow_succ, mul_assoc]
  have hzero : (2 : ZMod (2^n)) ^ n = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hiter, ← pow_mul, Nat.succ_mul, pow_add, hzero, mul_zero, zero_mul, zero_mul]
  rfl

/-- On two digits, an image cylinder has the ratio of cardinalities of the
coarse and fine grids. This normalization and the forward trace pass unchanged
to every equivariant finite quotient using its pushed orbit masses. -/
theorem pair_quotient_traces (n m : ℕ) (hm : 0 < m) (π : PairDigit n → Y)
    (g : Y → Y) (onto : Surjective π) (comm : Semiconj π (pairStep n m) g) :
    let c := (Fintype.card (PairDigit n) : ℝ) / Fintype.card (PairDigit (n+m))
    (quotientPullback g).trace = 1 ∧
      (descendedReverse π (pairStep n m) c).trace = ((2 : ℝ)^m)⁻¹ ^ 2 := by
  dsimp only
  obtain ⟨hforward, hreverse⟩ := descended_traces (pairStep n m) g π onto comm 0
    (by simp [pairStep]) n (pairStep_collapse n m hm)
    ((Fintype.card (PairDigit n) : ℝ) / Fintype.card (PairDigit (n+m)))
  refine ⟨hforward, hreverse.trans ?_⟩
  simp only [PairDigit, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  field_simp

end Curvy.RootTowerOrbitTrace
