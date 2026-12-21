import Framework.Products
import Framework.TwinLanguage

/-! Input-vertex counts for the synchronized construction. A fixed
menu of supplied ordinary binary gadgets is counted separately. The
witness itself is a diagram over the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace Holant.Framework
open Glue Spaces Structure
open scoped ComplexConjugate
variable {D A B C : Type} {F : Alphabet D}

/-- An exact count of original label occurrences outside the supplied
macros. The constructors retain all labels and all incidences. -/
inductive Cost (F : Alphabet D) (free : Set (Diagram F Bool)) :
    {A : Type} → Diagram F A → ℕ → Prop
  | atom (i : Fin F.count) : Cost F free (singleDiagram F i (Equiv.refl _)) 1
  | supplied {G : Diagram F Bool} (m : G ∈ free) : Cost F free G 0
  | vac {A : Type} [IsEmpty A] (G : Diagram F A) (h : G.vertices=0) : Cost F free G 0
  | perm {A B : Type} {G : Diagram F A} {k} (h : Cost F free G k) (e : A ≃ B) :
      Cost F free (rename G e) k
  | glue {A B C : Type} [Fintype A] {G : Diagram F (A ⊕ B)} {H : Diagram F (A ⊕ C)}
      {m n : ℕ} (a : Cost F free G m) (b : Cost F free H n) : Cost F free (join G H) (m+n)

namespace Cost
variable [Fintype D] [DecidableEq D]
variable {free : Set (Diagram F Bool)} {m n : ℕ}

def twin (G : Diagram F A) : Table (D × D) A := (Twin.duplicate _ G).eval

def layer (free : Set (Diagram F Bool)) (n : ℕ) (A : Type) :
    Submodule ℂ (Table (D × D) A) :=
  Submodule.span ℂ (twin '' {G : Diagram F A | Cost F free G n})

theorem member {G : Diagram F A} (m : Cost F free G n) :
    twin G ∈ layer free n A := Submodule.subset_span ⟨_,m,rfl⟩

theorem lift_input (free : Set (Diagram F Bool)) (i : Fin F.count) :
    (Twin.doubled F).entry i ∈ layer free 1 (Fin (F.arity i)) := by
  have m := member (Cost.atom (free := free) i)
  have e : twin (singleDiagram F i (Equiv.refl _))=(Twin.doubled F).entry i := by
    funext x
    rw [twin,Twin.duplicate_eval,singleDiagram_eval,singleDiagram_eval]
    rfl
  rwa [e] at m

theorem empty_layer (free : Set (Diagram F Bool)) (A : Type) [IsEmpty A] :
    (1 : Table (D × D) A) ∈ layer free 0 A := by
  let L : Empty → Fin F.count := Empty.elim
  let e : (Σ i, Fin (F.arity (L i))) ≃ A := Equiv.equivOfIsEmpty _ _
  let H := inputDiagram F L e
  have t : H.vertices=0 := by simp [H,inputDiagram,Diagram.ofWiring]
  have k (x : A → D) : H.eval x=1 := by simp [H,inputDiagram_eval]
  have a : twin H=1 := by ext;simp [twin,Twin.duplicate_eval,k]
  rw [← a]
  exact member (.vac H t)

theorem rename_mem {f : Table (D × D) A} (a : f ∈ layer free n A) (e : A ≃ B) :
    (fun x : B → D × D => f (x ∘ e)) ∈ layer free n B := by
  induction a using Submodule.span_induction with
  | mem _ p =>
    obtain ⟨g,h,rfl⟩ := p
    have k : twin (rename g e)=(fun x => twin g (x ∘ e)) := by
      funext x
      rw [twin,twin,Twin.duplicate_eval,Twin.duplicate_eval,eval_rename,eval_rename]
      rfl
    rw [← k]
    exact member (.perm h _)
  | zero => exact (layer free n B).zero_mem
  | add _ _ _ _ h k => exact (layer free n B).add_mem h k
  | smul z _ _ h => exact (layer free n B).smul_mem z h

theorem twin_join [Fintype A] [DecidableEq A] (G : Diagram F (A ⊕ B))
    (H : Diagram F (A ⊕ C)) : pair (twin G) (twin H)=twin (join G H) := by
  funext x
  simp only [pair,twin,Twin.duplicate_eval,eval_join,map_sum,map_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow A (fun _ => D) (fun _ => D))
    _ _ (fun t => ?_)
  rw [mul_mul_mul_comm]
  congr 3 <;> try apply congrArg (Diagram.eval _)
  all_goals (funext i; cases i <;> rfl)

end Cost
end Holant.Framework
