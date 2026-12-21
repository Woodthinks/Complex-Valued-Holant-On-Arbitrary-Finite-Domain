import Framework.BundleBridge

/-! Gluing one copy of a bridge onto each side of an operator belongs to the binary span. The equality of its class with a scalar identity can be tested directly against ordinary binary diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Spaces Systems

variable {B D : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} (J : Diagram F (Unit ⊕ B)) {P : Op D B}

def both : Bool × (Unit ⊕ B) ≃ (B × Bool) ⊕ Bool :=
  (layout Bool B).trans ((Equiv.sumComm Bool (Bool × B)).trans
    (Equiv.sumCongr (Equiv.prodComm Bool B) (Equiv.refl _)))

def ends : Diagram F ((B × Bool) ⊕ Bool) :=
  Glue.rename (Glue.gather fun _ : Bool => J) both

theorem bridge_pair (m : unbend P ∈ on F _) :
    toTable (bridge J * P * (bridge J)ᵀ) ∈ on F _ := by
  have t := paired (Spaces.change m (Equiv.sumEmpty _ Empty).symm) (Spaces.diagram (ends J))
  have u := Spaces.change t (Equiv.emptySum Empty _)
  convert u using 1
  funext x
  rw [pair,toTable,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  let z : (B → D) × (B → D) ≃ (B × Bool → D) :=
    ⟨fun w b => if b.2 then w.2 b.1 else w.1 b.1,
     fun f => (fun b => f (b,false),fun b => f (b,true)),
     fun _ => rfl, by intro f;funext ⟨b,c⟩;cases c <;> rfl⟩
  apply Fintype.sum_equiv z
  rintro ⟨y,w⟩
  rw [ends,Glue.eval_rename,Glue.gather_eval,Fintype.prod_bool]
  have s (a : Bool) : (fun b => (Sum.elim (z (y,w)) ((x ∘ Equiv.emptySum Empty Bool) ∘ Sum.inr) ∘ both) (a,b))=
      Sum.elim (fun _ : Unit => x a) (fun b => z (y,w) (b,a)) := by
    funext b;cases b <;> rfl
  rw [s true,s false]
  change bridge J (x false) y * P y w * bridge J (x true) w=
    P y w * (bridge J (x true) w * bridge J (x false) y)
  rw [mul_comm (bridge J (x false) y),mul_assoc,mul_comm (bridge J (x false) y)]

end Holant.Framework.BundledEdges
