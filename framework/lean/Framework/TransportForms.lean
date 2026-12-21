import Framework.Centralizer

/-! Normalizers and orthogonal equivalence of embedded lists. All equations are identities of concrete matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
variable {A B N T X : Mat D} {L P : Set (Mat D)}

def view (A : Mat D) (L : Set (Mat D)) : Set (Mat D) :=
  {Y | ∃ X ∈ L, A*X=Y*A}

def conjugate (A X : Mat D) := A*X*A⁻¹

theorem outer (u : IsUnit A) (X : Mat D) : conjugate A X*A=A*X := by
  rw [conjugate,Matrix.mul_assoc,inv u,Matrix.mul_one]

theorem inner (u : IsUnit A) (X : Mat D) : A*(A⁻¹*(X*A))=X*A := by
  rw [← Matrix.mul_assoc,right u,Matrix.one_mul]

theorem compose (v : IsUnit B) (A : Mat D) (L : Set (Mat D)) : view (A*B) L=view A (view B L) := by
  ext Y
  constructor
  · rintro ⟨X,h,t⟩
    refine ⟨_,⟨X,h,(outer v X).symm⟩,v.mul_right_cancel ?_⟩
    rw [Matrix.mul_assoc,outer v,← Matrix.mul_assoc,t,Matrix.mul_assoc]
  rintro ⟨Z,⟨X,h,t⟩,k⟩
  exact ⟨X,h,by rw [Matrix.mul_assoc,t,← Matrix.mul_assoc,k,Matrix.mul_assoc]⟩

theorem undo (u : IsUnit A) (L : Set (Mat D)) : view A⁻¹ (view A L)=L := by
  rw [← compose u,inv u]
  ext X
  change (∃ Y ∈ L, 1*Y=X*1) ↔ _
  simp

structure Normalizes (L : Set (Mat D)) (N : Mat D) : Prop where
  unit : IsUnit N
  list : view N L=L

theorem Central.normalizes (c : Central L T) : Normalizes L T := by
  refine ⟨c.1,Set.ext fun Y => ?_⟩
  constructor
  · rintro ⟨X,h,t⟩
    rwa [← c.1.mul_right_cancel ((c.2 X h).symm.trans t)]
  exact fun h => ⟨Y,h,c.2 Y h⟩

theorem Normalizes.mul (n : Normalizes L N) (t : Normalizes L T) : Normalizes L (N*T) :=
  ⟨n.unit.mul t.unit,by rw [compose t.unit,t.list,n.list]⟩

omit [DecidableEq D] in
theorem pull_comp (C A B : Mat D) : pull C (A*B)=pull (pull C A) B := by
  simp only [pull,transpose_mul,Matrix.mul_assoc]

omit [DecidableEq D] in
theorem gram_mul (A B : Mat D) : gram (A*B)=pull (gram A) B := by
  simp only [pull,gram,transpose_mul,Matrix.mul_assoc]

theorem equal_gram (h : IsUnit A) (e : gram A=gram B) :
    ∃ O : Mat D, Oᵀ*O=1 ∧ O*A=B := by
  refine ⟨B*A⁻¹,?_,by rw [Matrix.mul_assoc,inv h,Matrix.mul_one]⟩
  change gram (B*A⁻¹)=1
  rw [gram_mul,← e,← gram_mul,right h,gram,transpose_one,Matrix.one_mul]

end Holant.Framework.Forms
