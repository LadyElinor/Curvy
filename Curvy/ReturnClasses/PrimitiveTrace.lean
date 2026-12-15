module

public import Curvy.ReturnClasses.Endpoints
public import Curvy.ReturnClasses.DetectedGaps
public import Curvy.ReturnClasses.Repeated

/-! # Positive primitive lifts of the marked trace

The residue fiber can be nonempty yet contain no positive primitive
solution. At fixed endpoints strict orientation bounds the actual middle
integer. Filter that finite interval and compare its trace to the optimizer.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Four
open Companions Marked
noncomputable section

variable (q : Chain) {K : Caps}

/-- Both inside orientations imply both outside orientations. -/
theorem oriented (x y z : ℕ) :
    q.b*x < q.a*y ∧ q.d*y < q.b*z ↔ ∃ m : Profile, m.positive ∧ q.realizes m x y z := by
  constructor
  · rintro ⟨hu,hv⟩
    have he : q.d*x < q.a*z := Nat.lt_of_mul_lt_mul_left (a := q.b)
      (by linarith only [Nat.mul_lt_mul_of_pos_left hu q.hd, Nat.mul_lt_mul_of_pos_left hv q.ha])
    have hw : q.d*(x+y) < (q.a+q.b)*z := by linarith only [he,hv]
    have ht : (q.b+q.d)*x < q.a*(y+z) := by linarith only [he,hu]
    obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_lt hu
    obtain ⟨v,ev⟩ := Nat.exists_eq_add_of_lt hv
    obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_lt hw
    obtain ⟨t,et⟩ := Nat.exists_eq_add_of_lt ht
    exact ⟨⟨u+1,v+1,w+1,t+1⟩, ⟨Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _⟩,
      by simpa [add_assoc] using eu, by simpa [add_assoc] using ev,
      by simpa [add_assoc] using ew, by simpa [add_assoc] using et⟩
  · rintro ⟨m,hm,h⟩
    rw [h.1,h.2.1]
    exact ⟨Nat.lt_add_of_pos_right hm.1, Nat.lt_add_of_pos_right hm.2.1⟩

def legal (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (q.b*x < q.a*y ∧ q.d*y < q.b*z) ∧ primitive x y z

open Classical in
def weight (K : Caps) (x y z : ℕ) : ℝ := if legal q x y z then signal q K x y z else 0

def primitiveOp (K : Caps) (x z : ℕ) : Matrix (Fin (q.b*z)) (Fin (q.b*z)) ℝ :=
  Matrix.diagonal fun y => weight q K x y.val z

variable (hK : Ready q K)
include hK

theorem primitive_iff (x z : ℕ) :
    (primitiveOp q K x z).trace ≠ 0 ↔ ∃ y : ℕ, legal q x y z ∧ signal q K x y z ≠ 0 := by
  classical
  have hn (y : ℕ) : 0 ≤ weight q K x y z := by
    rw [weight, Four.signal_eq q hK]
    split_ifs <;> positivity
  rw [primitiveOp, Matrix.trace_diagonal]
  constructor
  · intro h
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [weight] at hy
    split at hy
    · exact ⟨_,by assumption,hy⟩
    · exact absurd rfl hy
  · rintro ⟨y,hl,h⟩
    have hy : y < q.b*z := (Nat.le_mul_of_pos_left y q.hd).trans_lt hl.2.2.2.1.2
    refine (Finset.sum_pos' (fun i _ => hn i.val) ⟨⟨y,hy⟩,Finset.mem_univ _,?_⟩).ne'
    exact lt_of_le_of_ne (hn y) (by rw [weight, ite_eq_left hl]; exact Ne.symm h)

theorem necessary (x z : ℕ) (h : (primitiveOp q K x z).trace ≠ 0) : passes q x z := by
  obtain ⟨y,_,hy⟩ := (primitive_iff q hK x z).mp h
  exact (eliminate q x z).mp ((lift q x z).mpr ⟨↑y,(nonzero q hK x y z).mp hy⟩)

theorem reuse_iff {m : Profile} {x y z : ℕ} (h : q.realizes m x y z) :
    signal q K x y z ≠ 0 ↔ q.reuses x y z := by
  rw [signal_joint q K hK]
  exact joint_iff h

theorem profile_iff {m : Profile} (hm : m.positive) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z ∧
      signal q K x y z ≠ 0 ∧ primitive x y z) ↔
      q.balanced m ∧ q.admissible m ∧ m.sameParity := by
  rw [← Chain.primitive_spectrum hm]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h,hn,hp⟩
    exact ⟨x,y,z,hx,hy,hz,h,(reuse_iff q hK h).mp hn,hp⟩
  · rintro ⟨x,y,z,hx,hy,hz,h,hn,hp⟩
    exact ⟨x,y,z,hx,hy,hz,h,(reuse_iff q hK h).mpr hn,hp⟩

def spans (K : Caps) : Set ℝ :=
  {r | ∃ x z : ℕ, (primitiveOp q K x z).trace ≠ 0 ∧ q.span x z = r}

theorem spans_eq : spans q K = q.gaps := by
  ext r
  constructor
  · rintro ⟨x,z,h,e⟩
    obtain ⟨y,⟨hx,hy,hz,ho,hp⟩,hn⟩ := (primitive_iff q hK x z).mp h
    obtain ⟨m,hm,hh⟩ := (oriented q x y z).mp ho
    exact ⟨m,x,y,z,hm,hx,hy,hz,hh,(reuse_iff q hK hh).mp hn,hp,e⟩
  · rintro ⟨m,x,y,z,hm,hx,hy,hz,h,hr,hp,e⟩
    exact ⟨x,z,(primitive_iff q hK x z).mpr ⟨y,⟨hx,hy,hz,
      (oriented q x y z).mpr ⟨m,hm,h⟩,hp⟩,(reuse_iff q hK h).mpr hr⟩,e⟩

theorem levels (r : ℝ) : r ∈ spans q K ↔ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ q.test k l ∧
    (q.score k l : ℝ) / (q.a*q.b*q.d : ℕ) = r := by
  rw [spans_eq q hK, q.mem_gaps_iff]

theorem minimum : IsLeast (spans q K) q.gap := by
  rw [spans_eq q hK]
  exact q.gap_isLeast

theorem bounded : ∃ k l : ℕ, 0 < k ∧ k ≤ 2*q.modulus ∧ 0 < l ∧ l ≤ 2*q.modulus ∧
    q.test k l ∧ IsLeast (spans q K) ((q.score k l : ℝ) / (q.a*q.b*q.d : ℕ)) := by
  obtain ⟨k,l,hk,bk,hl,bl,ht,e⟩ := q.optimum_spec.1
  exact ⟨k,l,hk,bk,hl,bl,ht,by rw [e]; exact minimum q hK⟩

omit hK in
theorem no_uniform (ε c : ℝ) (he : ε ≤ 1/4) (hc : 0 < c) :
    ∃ d : Chain, d.sixDistinct ∧ ∀ k : Caps, Ready d k → (spans d k).Nonempty ∧
      ∀ r ∈ spans d k, c * (d.support : ℝ)^ε < r := by
  obtain ⟨n,hd,hl⟩ := Distinct.no_uniform ε c he hc
  refine ⟨Distinct.chain n,hd,fun k hk => ?_⟩
  have h := minimum _ hk
  exact ⟨⟨_,h.1⟩,fun _ hr => hl.trans_le (h.2 hr)⟩

omit hK in
theorem repeated {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : Ready (Repeated.chain hp k) K)
    (x z : ℕ) (h : (primitiveOp (Repeated.chain hp k) K x z).trace ≠ 0) :
    p^k ∣ z-x ∧ p^k ≤ z-x := by
  obtain ⟨y,hl,hn⟩ := (primitive_iff _ hk x z).mp h
  obtain ⟨m,hm,e⟩ := (oriented _ x y z).mp hl.2.2.2.1
  rw [signal_joint _ _ hk] at hn
  exact Repeated.separation hp hm e hn

end
end Curvy.ReturnClasses.Four
