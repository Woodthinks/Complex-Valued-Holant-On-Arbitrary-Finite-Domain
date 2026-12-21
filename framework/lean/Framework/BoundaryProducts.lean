import Framework.RectangularRank
import Framework.Rows

/-! A list of wires as a single matrix index. The signature matrix of a common-end gluing is a rectangular product with one transpose. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework.Rectangular
open Matrix

variable {A B C D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def profile (H : Diagram F (A ⊕ B)) : Matrix (A → D) (B → D) ℂ :=
  Matrix.of fun x y => H.eval (Sum.elim x y)

def ports (A : Type) : A × Bool ≃ A ⊕ A where
  toFun p := if p.2 then .inr p.1 else .inl p.1
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def order (B : Bool → Type) : Sigma B ≃ B true ⊕ B false where
  toFun | ⟨false,b⟩ => .inr b
        | ⟨true,b⟩ => .inl b
  invFun := Sum.elim (fun b => ⟨true,b⟩) (fun b => ⟨false,b⟩)
  left_inv := by rintro ⟨_|_,i⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem pair [Fintype A] [DecidableEq A] (X : Diagram F (A ⊕ B)) (Y : Diagram F (A ⊕ C)) :
    profile (Glue.join X Y)=(profile X)ᵀ*profile Y := by
  ext x y
  rw [profile,Matrix.of_apply,Glue.eval_join,Matrix.mul_apply]
  rfl

theorem reverse {R : Bool → Type} (W : Diagram F (Sigma R)) :
    profile (Glue.rename W (order R))=(matrix W)ᵀ := by
  ext x y
  rw [profile,Matrix.of_apply,Glue.eval_rename,entries W];rfl

theorem disjoin (H : Cut.Open F A) :
    profile (Glue.rename H (ports A))=Cut.transfer H := by
  ext x y
  rw [profile,Matrix.of_apply,Glue.eval_rename,Cut.transfer,Matrix.of_apply]
  apply congrArg H.eval
  funext ⟨i,b⟩;cases b <;> rfl

theorem bind (H : Diagram F (A ⊕ A)) :
    Cut.transfer (Glue.rename H (ports A).symm)=profile H := by
  ext x y
  rw [Cut.transfer,Matrix.of_apply,Glue.eval_rename,profile,Matrix.of_apply]
  apply congrArg H.eval
  funext i;cases i <;> rfl

end Holant.Framework.Rectangular
