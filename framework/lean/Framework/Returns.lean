import Framework.ReturnLines

/-! A nonzero eigenvalue becomes a diagonal return after an explicit common power. The argument follows a line detected by a left eigenvector. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Returns.Coordinates
open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (B : Coordinates J I)

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem hit (u : ℕ → I) : ∃ r s, r<s ∧ s ≤ Fintype.card I ∧ u r=u s := by
  obtain ⟨i,j,n,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card I+1) => u k.val) (by simp)
  rcases lt_or_gt_of_ne n with p|p
  · exact ⟨i,j,p,Nat.le_of_lt_succ j.isLt,h⟩
  · exact ⟨j,i,p,Nat.le_of_lt_succ i.isLt,h.symm⟩

theorem cycle {A : Matrix J J ℂ} (h : B.monomial A) {x : ℂ} (f : x ∈ A.charpoly.roots)
    (n : x ≠ 0) : ∃ i k, 0<k ∧ k ≤ Fintype.card I ∧ A^k *ᵥ B.V i=x^k • B.V i := by
  obtain ⟨z,hz,d⟩ := left f
  obtain ⟨i,hi⟩ := B.visible z hz
  choose u b e using B.follow h i
  have p (k : ℕ) : b k ≠ 0 ∧ z ⬝ᵥ B.V (u k) ≠ 0 := by
    have a := d k (B.V i)
    rw [e,dotProduct_smul,smul_eq_mul] at a
    exact mul_ne_zero_iff.mp (a.symm ▸ mul_ne_zero (pow_ne_zero k n) hi)
  obtain ⟨r,s,a,c,t⟩ := hit u
  let k := s-r
  have w : A^k *ᵥ B.V (u r)=((b r)⁻¹*b s) • B.V (u r) := by
    have first : B.V (u r)=(b r)⁻¹ • (A^r *ᵥ B.V i) := by
      rw [e,inv_smul_smul₀ (p r).1]
    calc
      _ = (b r)⁻¹ • (A^(k+r) *ᵥ B.V i) := by
        rw [first,mulVec_smul,mulVec_mulVec,pow_add]
      _ = _ := by rw [show k+r=s by omega,e,← t,smul_smul]
  have m := d k (B.V (u r))
  rw [w,dotProduct_smul,smul_eq_mul] at m
  rw [mul_right_cancel₀ (p r).2 m] at w
  exact ⟨u r,k,by omega,by omega,w⟩

theorem returned {A : Matrix J J ℂ} (h : B.monomial A) {x : ℂ} (f : x ∈ A.charpoly.roots)
    (n : x ≠ 0) :
    ∃ i, B.ret (A^(Fintype.card I).factorial) i=x^(Fintype.card I).factorial := by
  obtain ⟨i,k,p,q,w⟩ := B.cycle h f n
  have a (u : ℕ) : A^(k*u) *ᵥ B.V i=x^(k*u) • B.V i := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,pow_add,← mulVec_mulVec,w,mulVec_smul,ih,smul_smul,pow_add,mul_comm]
  exact ⟨i,by
    obtain ⟨u,t⟩ := Nat.dvd_factorial p q
    rw [ret,t,a,B.rule,ite_eq_left rfl]⟩

end Holant.Framework.Returns.Coordinates
