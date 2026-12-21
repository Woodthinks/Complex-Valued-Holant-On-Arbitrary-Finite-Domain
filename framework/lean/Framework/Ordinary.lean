import Framework.FiniteDescent
import Framework.Symmetric

/-! A minimum **ordinary** rank also controls the four tables. For
this version, no trace hypothesis or closure under interpolation is
needed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Rows
open Matrix
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℂ)} {A W : Matrix D D ℂ}
variable {X Y U V : Matrix D R ℂ}

def Least (S : Submonoid (Matrix D D ℂ)) (A : Matrix D D ℂ) : Prop :=
  A ∈ S ∧ A ≠ 0 ∧ ∀ W ∈ S, W ≠ 0 → A.rank ≤ W.rank

omit [DecidableEq D] in
theorem retract {P Q : Matrix R D ℂ} (p : P*X=1) (q : Q*Y=1)
    (C : Matrix R R ℂ) : P*(X*C*Yᵀ)*Qᵀ=C := by
  have e : Yᵀ * Qᵀ = 1 := by rw [← transpose_mul,q,transpose_one]
  rw [← Matrix.mul_assoc P,← Matrix.mul_assoc P,p,Matrix.one_mul,Matrix.mul_assoc,e,mul_one]

theorem ordinary_corner (tr : ∀ M ∈ S, Mᵀ ∈ S) (m : Least S A)
    (e : A=X*Yᵀ) (r : A.rank=Fintype.card R) {P Q : Matrix R D ℂ}
    (p : P*X=1) (q : Q*Y=1) (w : W ∈ S)
    (u : U=X ∨ U=Y) (v : V=X ∨ V=Y) :
    Uᵀ*W*V=0 ∨ IsUnit (Uᵀ*W*V) := by
  have xy : X*Yᵀ ∈ S := e ▸ m.1
  have yx : Y*Xᵀ ∈ S := by simpa only [transpose_mul,transpose_transpose] using tr _ xy
  have front : ∃ B : Matrix D R ℂ, ∃ L : Matrix R D ℂ, B*Uᵀ ∈ S ∧ L*B=1 := by
    rcases u with rfl|rfl
    · exact ⟨_,_,yx,q⟩
    · exact ⟨_,_,xy,p⟩
  have back : ∃ B : Matrix D R ℂ, ∃ L : Matrix R D ℂ, V*Bᵀ ∈ S ∧ L*B=1 := by
    rcases v with rfl|rfl
    · exact ⟨_,_,xy,q⟩
    · exact ⟨_,_,yx,p⟩
  obtain ⟨B,L,b,l⟩ := front
  obtain ⟨C,K,c,k⟩ := back
  let T := Uᵀ*W*V
  have t : B*T*Cᵀ ∈ S := by
    simpa only [T,Matrix.mul_assoc] using S.mul_mem (S.mul_mem b w) c
  by_cases ne : B*T*Cᵀ=0
  · left
    exact (retract l k T).symm.trans (by rw [ne,Matrix.mul_zero,Matrix.zero_mul])
  right
  exact full_rank (r.ge.trans ((m.2.2 _ t ne).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))))

theorem Least.gram (m : Least S A) (tr : ∀ M ∈ S, Mᵀ ∈ S)
    (ne : A*Aᵀ ≠ 0) : Least S (A*Aᵀ) ∧ (A*Aᵀ)ᵀ=A*Aᵀ ∧ (A*Aᵀ).rank=A.rank := by
  have a := S.mul_mem m.1 (tr _ m.1)
  have e := le_antisymm (rank_mul_le_left _ _) (m.2.2 _ a ne)
  exact ⟨⟨a,ne,fun W w n => e.le.trans (m.2.2 W w n)⟩,
    by rw [transpose_mul,transpose_transpose],e⟩

theorem Least.high (m : Least S A) (tr : ∀ M ∈ S, Mᵀ ∈ S)
    (hi : Fintype.card D < 2*A.rank) : Least S (A*Aᵀ) ∧ (A*Aᵀ)ᵀ=A*Aᵀ ∧
      (A*Aᵀ).rank=A.rank := by
  apply m.gram tr
  intro e
  have le := (Rank.gram A).1
  rw [e,rank_zero] at le
  omega

theorem compressed_row (S : Submonoid (Matrix D D ℂ)) (u : ∀ M ∈ S, M ≠ 0 → IsUnit M) :
    InRowAt S .F0 ∨ InRowAt S .I0 := by
  have h (X) (x : X ∈ S) : X ∈ boundary S := by
    by_cases e : X=0
    · exact e.symm ▸ zero_mem S
    exact include_unit ⟨x,u _ x e⟩
  by_cases f : (directions S).Finite
  · exact .inl ⟨f,h⟩
  exact .inr ⟨f,h⟩

/-- A nonzero symmetric direction in a cross table gives a symmetric
rank-minimal matrix on the original states. -/
theorem Frame.realize_symmetric (f : Frame S X Y) (tr : ∀ M ∈ S, Mᵀ ∈ S)
    (w : W ∈ S) (ne : Yᵀ*W*Y ≠ 0) (hs : (Yᵀ*W*Y)ᵀ=Yᵀ*W*Y) :
    ∃ H : Matrix D R ℂ, H*Hᵀ ∈ S ∧ (H*Hᵀ).rank=Fintype.card R ∧
      ∃ P, P*H=(1 : Matrix R R ℂ) := by
  let g := f.swap tr
  have b := f.through g w
  have v := f.unit g b ne
  obtain ⟨L,e,u⟩ := Rank.unit_symmetric hs v
  have eq : X*L*(X*L)ᵀ = X*(Yᵀ*W*Y)*Xᵀ := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,e]
  refine ⟨X*L,by rwa [eq],?_,L⁻¹ * Yᵀ,?_⟩
  · rw [eq,f.rank g,rank_of_isUnit _ v]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Yᵀ,f.pair,mul_one,
      Matrix.nonsing_inv_mul L ((isUnit_iff_isUnit_det _).mp u)]

end Holant.Framework.Rows
