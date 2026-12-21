import Framework.Involution
import Framework.Factor

/-! Orthogonal and hyperbolic coordinates for a normalized order-two
generator on any number of states. The matrices below are frames for
the two summands, with their full coordinate and Gram identities. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace Holant.Framework.Involution
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D] {J : Matrix D D ℂ}

def Normal (J : Matrix D D ℂ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r+s = Fintype.card D ∧
    ∃ (X : Matrix D (Fin r) ℂ) (Y : Matrix D (Fin s) ℂ),
      Xᵀ*X=1 ∧ Yᵀ*Y=1 ∧ Xᵀ*Y=0 ∧
      X*Xᵀ + Y*Yᵀ = 1 ∧ J*X=X ∧ J*Y= -Y

def Hyperbolic (J : Matrix D D ℂ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ 2*r = Fintype.card D ∧
    ∃ X Y : Matrix D (Fin r) ℂ, Xᵀ*X=0 ∧ Yᵀ*Y=0 ∧ Xᵀ*Y=1 ∧ Yᵀ*X=1 ∧
      X*Yᵀ + Y*Xᵀ = 1 ∧ J*X=X ∧ J*Y= -Y

theorem normal (sq : J*J=1) (ne : J ≠ 1) (neg : J ≠ -1) (t : Jᵀ=J) :
    Normal J := by
  let P := plus J
  let Q := minus J
  have h : Split J P Q := split sq
  obtain ⟨a,b⟩ := h.nontrivial ne neg
  have ex := Visible.orthogonal_factor h.left (by simp [P,plus,t])
  generalize xp : P.rank = p at ex
  obtain ⟨X,hX,eX⟩ := ex
  have ey := Visible.orthogonal_factor h.right (by simp [Q,minus,t])
  generalize yq : Q.rank = q at ey
  obtain ⟨Y,hY,eY⟩ := ey
  have px : P*X=X := by rw [← hX,Matrix.mul_assoc,eX,Matrix.mul_one]
  have qy : Q*Y=Y := by rw [← hY,Matrix.mul_assoc,eY,Matrix.mul_one]
  refine ⟨p,q,xp ▸ a,yq ▸ b,by rw [← xp,← yq,h.dimensions],X,Y,eX,eY,?_,by rw [hX,hY,h.unit],?_,?_⟩
  · have eq : Xᵀ*P=Xᵀ := by rw [← hX,← Matrix.mul_assoc,eX,Matrix.one_mul]
    calc Xᵀ*Y = Xᵀ*P*(Q*Y) := by rw [eq,qy]
         _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc Xᵀ,h.orth,Matrix.mul_zero,Matrix.zero_mul]
  · exact (show J * X = J * (P * X) by rw [px]).trans
      (by rw [← Matrix.mul_assoc,h.action.1,px])
  · exact (show J * Y = J * (Q * Y) by rw [qy]).trans
      (by rw [← Matrix.mul_assoc,h.action.2,Matrix.neg_mul,qy])

theorem hyperbolic (sq : J*J=1) (ne : J ≠ 1) (neg : J ≠ -1) (t : Jᵀ= -J) :
    Hyperbolic J := by
  let P := plus J
  let Q := minus J
  have h : Split J P Q := split sq
  have tr : Pᵀ = Q := by simp [P,Q,plus,minus,t,sub_eq_add_neg]
  have dims := h.dimensions
  rw [← tr,rank_transpose,← two_mul] at dims
  have ex := Rank.factor P
  generalize xp : P.rank = p at ex dims
  obtain ⟨X,Y,L,R,f,l,r⟩ := ex
  have g : Q = Y*Xᵀ := by rw [← tr,f,transpose_mul,transpose_transpose]
  have lp : L*P = Yᵀ := by rw [f,← Matrix.mul_assoc,l,Matrix.one_mul]
  have pr : P*Rᵀ = X := by rw [f,Matrix.mul_assoc,← transpose_mul,r,transpose_one,Matrix.mul_one]
  have rq : R*Q = Xᵀ := by rw [g,← Matrix.mul_assoc,r,Matrix.one_mul]
  have ql : Q*Lᵀ = Y := by rw [g,Matrix.mul_assoc,← transpose_mul,l,transpose_one,Matrix.mul_one]
  refine ⟨p,xp ▸ (h.nontrivial ne neg).1,dims,X,Y,?_,?_,?_,?_,?_,?_,?_⟩
  · calc Xᵀ*X = R*Q*(P*Rᵀ) := by rw [rq,pr]
         _ = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc R,h.other,Matrix.mul_zero,Matrix.zero_mul]
  · calc Yᵀ*Y = L*P*(Q*Lᵀ) := by rw [lp,ql]
         _ = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc L,h.orth,Matrix.mul_zero,Matrix.zero_mul]
  · calc Xᵀ*Y = R*Q*(Q*Lᵀ) := by rw [rq,ql]
         _ = 1 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc R,h.right,Matrix.mul_assoc,ql,r]
  · calc Yᵀ*X = L*P*(P*Rᵀ) := by rw [lp,pr]
         _ = 1 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc L,h.left,Matrix.mul_assoc,pr,l]
  · rw [← f,← g,h.unit]
  · rw [← pr,← Matrix.mul_assoc,h.action.1]
  · rw [← ql,← Matrix.mul_assoc,h.action.2,Matrix.neg_mul]

theorem alternatives (sq : J*J=1) (ne : J ≠ 1) (neg : J ≠ -1)
    (t : Jᵀ=J ∨ Jᵀ= -J) : Normal J ∨ Hyperbolic J :=
  t.imp (normal sq ne neg) (hyperbolic sq ne neg)

end Holant.Framework.Involution
