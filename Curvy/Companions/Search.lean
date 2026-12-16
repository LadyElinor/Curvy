module

public import Curvy.Companions.Completion

/-! # An exact finite search for the least end-to-end relative gap

The positive inner levels can be reduced modulo twice the modulus, using
the positive residue for zero. This preserves feasibility and decreases
the objective weakly. The factor two keeps the outer parities unchanged.
-/

@[expose] public section
namespace Curvy.Companions.Chain
noncomputable section
variable (q : Chain)

def eligible (k l : ℕ) := q.joins (k*q.minima.u) (l*q.minima.v)

/-- Numerator of z/d - x/a over the fixed denominator a*b*d. -/
def score (k l : ℕ) := q.d*(k*q.minima.u) + q.a*(l*q.minima.v)

theorem score_eq {m : Profile} {x y z k l : ℕ} (h : q.realizes m x y z)
    (hu : m.u = k*q.minima.u) (hv : m.v = l*q.minima.v) :
    q.a*q.b*z = q.b*q.d*x + q.score k l := by
  rw [score,← hu,← hv]
  linarith only [congrArg (fun n => q.d*n) h.1,congrArg (fun n => q.a*n) h.2.1]

private lemma div_parity (a : ℕ) {t : ℕ} (ht : q.b ∣ t) :
    (a+2*t)/q.b % 2 = a/q.b % 2 := by
  obtain ⟨v,rfl⟩ := ht
  rw [mul_left_comm 2, Nat.add_mul_div_left _ _ q.hb]
  omega

private lemma keep_parity (u v r s : ℕ) (hl : q.b ∣ q.leftNum r s)
    (hr : q.b ∣ q.rightNum r s) :
    (q.complete (u+2*r) (v+2*s)).sameParity ↔ (q.complete u v).sameParity := by
  have l : q.leftNum (u+2*r) (v+2*s) = q.leftNum u v + 2*q.leftNum r s := by
    unfold leftNum; ring
  have t : q.rightNum (u+2*r) (v+2*s) = q.rightNum u v + 2*q.rightNum r s := by
    unfold rightNum; ring
  simp only [Profile.sameParity,complete,l,t,q.div_parity _ hl,q.div_parity _ hr,
    show (u+2*r)%2 = u%2 by omega,show (v+2*s)%2 = v%2 by omega]

theorem periodic {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (i j : ℕ) :
    q.eligible (k+2*q.modulus*i) (l+2*q.modulus*j) ↔ q.eligible k l := by
  have hd : q.modulus ∣ q.α*(q.modulus*i) + q.β*(q.modulus*j) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨l',r'⟩ := (q.reduction _ _).mpr hd
  have eq : q.α*(k+2*q.modulus*i) + q.β*(l+2*q.modulus*j) =
      q.α*k+q.β*l + 2*(q.α*(q.modulus*i) + q.β*(q.modulus*j)) := by ring
  unfold eligible
  rw [levels_iff (Nat.add_pos_left hk _) (Nat.add_pos_left hl _),levels_iff hk hl,eq,
    Nat.dvd_add_left (dvd_mul_of_dvd_right hd 2),
    show (k+2*q.modulus*i)*q.minima.u = k*q.minima.u+2*(q.modulus*i*q.minima.u) by ring,
    show (l+2*q.modulus*j)*q.minima.v = l*q.minima.v+2*(q.modulus*j*q.minima.v) by ring]
  exact and_congr_right fun _ => q.keep_parity _ _ _ _
    (dvd_trans (dvd_mul_right _ _) l') (dvd_trans (dvd_mul_right _ _) r')

private lemma reduce_pos {k : ℕ} (hk : 0 < k) :
    ∃ u i : ℕ, 0 < u ∧ u ≤ 2*q.modulus ∧ k = u + 2*q.modulus*i := by
  have hp := Nat.mul_pos (by decide : 0 < 2) q.modulus_pos
  have := Nat.mod_lt (k-1) hp
  have := Nat.mod_add_div (k-1) (2*q.modulus)
  exact ⟨(k-1)%(2*q.modulus)+1,(k-1)/(2*q.modulus),by omega,by omega,by omega⟩

theorem bounded_optimum :
    ∃ k l : ℕ, 0 < k ∧ k ≤ 2*q.modulus ∧ 0 < l ∧ l ≤ 2*q.modulus ∧ q.eligible k l ∧
      ∀ i j : ℕ, 0 < i → 0 < j → q.eligible i j → q.score k l ≤ q.score i j := by
  classical
  have ex : ∃ s : ℕ, ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ q.eligible i j ∧ q.score i j = s := by
    obtain ⟨k,hk,h⟩ := q.exists_shared
    exact ⟨_,k,k,hk,hk,h,rfl⟩
  obtain ⟨i,j,hi,hj,h,e⟩ := Nat.find_spec ex
  obtain ⟨k,r,hk,bk,rfl⟩ := q.reduce_pos hi
  obtain ⟨l,s,hl,bl,rfl⟩ := q.reduce_pos hj
  refine ⟨k,l,hk,bk,hl,bl,(q.periodic hk hl r s).mp h,fun u v hu hv g => ?_⟩
  apply le_trans _ (Nat.find_min' ex ⟨u,v,hu,hv,g,rfl⟩)
  rw [← e]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

end
end Curvy.Companions.Chain
