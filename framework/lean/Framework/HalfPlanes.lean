import Framework.Clifford

/-! A half-dimensional terminal frame gives a single common set of
graph coordinates and a single real subspace of conformal matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Clifford
open Matrix Submodule Euclidean Module
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℝ)} {X : Matrix D R ℝ}

theorem complete (x : Xᵀ*X=1) (d : Fintype.card D=2*Fintype.card R) :
    ∃ Y : Matrix D R ℝ, Yᵀ*Y=1 ∧ X*Xᵀ+Y*Yᵀ=1 := by
  let Q := 1-X*Xᵀ
  have q : Qᵀ=Q := by unfold Q; rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have p : Q*Q=Q := by
    unfold Q
    rw [sub_mul,one_mul,mul_sub,mul_one,← Matrix.mul_assoc,Matrix.mul_assoc X Xᵀ X,x,
      Matrix.mul_one,sub_self,sub_zero]
  obtain ⟨U,o,w,_,e⟩ := gram_form Q
  rw [q,p] at e
  have idm : w*w=w := o.inj (by rw [← o.mul,← e,p])
  have pw : peak w 1=w := by
    funext i
    have hi : w i*w i=w i := congrFun idm i
    have z : w i*(w i-1)=0 := by rw [mul_sub,hi,mul_one,sub_self]
    rcases mul_eq_zero.mp z with hi|hi
    · simp [peak,hi]
    · simp [peak,sub_eq_zero.mp hi]
  obtain ⟨n,Z,z,l⟩ := peak_frame o w 1
  rw [pw,← e] at l
  have a := congrArg Matrix.trace l
  rw [trace_mul_comm,z,trace_one,Fintype.card_fin] at a
  unfold Q at a
  rw [trace_sub,trace_mul_comm X,x,trace_one,trace_one,d,Nat.cast_mul,Nat.cast_ofNat] at a
  have c : n=Fintype.card R := by exact_mod_cast (show (n : ℝ)=(Fintype.card R : ℝ) by linarith)
  let f := Fintype.equivFinOfCardEq (α := R) c.symm
  let Y := Z.submatrix id f
  refine ⟨Y,?_,?_⟩
  · ext i j
    change (Zᵀ*Z) (f i) (f j) = (1 : Matrix R R ℝ) i j
    simp [z,one_apply]
  · have y : Y*Yᵀ=Q := by
      rw [← l]
      ext i j
      exact Fintype.sum_equiv f _ _ (fun k => rfl)
    rw [y]
    exact add_sub_cancel _ _

def planes (S : Submonoid (Matrix D D ℝ)) (X : Matrix D R ℝ) :=
  {U | (∃ W ∈ S, W*X=U) ∧ Uᵀ*U=1}

variable [Nonempty R]

theorem half (f : Terminal S X) (h : Closed S) (d : Fintype.card D=2*Fintype.card R) :
    ∃ Y : Matrix D R ℝ, Yᵀ*Y=1 ∧ X*Xᵀ+Y*Yᵀ=1 ∧
      PolarSpace (span ℝ (graphs (planes S X) X Y)) ∧
      (∀ U ∈ planes S X, Xᵀ*U=0 ∧ U=Y*(Yᵀ*U) ∨
        IsUnit (Xᵀ*U) ∧ ∃ M ∈ graphs (planes S X) X Y, U=(X+Y*M)*(Xᵀ*U)) := by
  obtain ⟨Y,y,e⟩ := complete f.orth d
  have x : X ∈ planes S X := ⟨⟨1,S.one_mem,Matrix.one_mul X⟩,f.orth⟩
  have pair : ∀ U ∈ planes S X, ∀ V ∈ planes S X, Conformal (Uᵀ*V) := by
    rintro _ ⟨⟨W,w,rfl⟩,_⟩ _ ⟨⟨V,v,rfl⟩,_⟩
    exact f.isoclinic h w v
  have u : ∀ U ∈ planes S X, Scalar (Uᵀ*U) := fun U t => by rw [t.2]; exact Scalar.one
  refine ⟨Y,y,e,all_polar (graphs_polar e x u pair),fun U t => ?_⟩
  rcases graph e (pair X x U t) with k|⟨k,r⟩
  · exact Or.inl k
  exact Or.inr ⟨k,_,⟨U,t,k.ne_zero,rfl⟩,r⟩

end Holant.Framework.Clifford
