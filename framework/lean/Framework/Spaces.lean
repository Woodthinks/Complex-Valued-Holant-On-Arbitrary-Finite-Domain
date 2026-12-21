import Framework.Glue
import Holant.Structure
import Mathlib.LinearAlgebra.Span.Basic

/-! Bilinear gluing in the actual diagram span. Empty boundaries
are allowed, so the same rule gives tensor products and evaluations. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Spaces
open Glue Structure
variable {D A B C : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

abbrev Table (D A : Type) := (A → D) → ℂ

def on (F : Alphabet D) (A : Type) : Submodule ℂ (Table D A) :=
  Submodule.span ℂ (Set.range (Diagram.eval (F := F) (B := A)))

theorem diagram (G : Diagram F A) : G.eval ∈ on F A :=
  Submodule.subset_span (Set.mem_range_self G)

theorem label (F : Alphabet D) (i : Fin F.count) : F.entry i ∈ on F (Fin (F.arity i)) := by
  have e := diagram (singleDiagram F i (Equiv.refl _))
  rwa [show (singleDiagram F i (Equiv.refl _)).eval=F.entry i from
    funext fun x => singleDiagram_eval _ _ _ x] at e

theorem empty (F : Alphabet D) (A : Type) [IsEmpty A] : (1 : Table D A) ∈ on F A := by
  let L : Empty → Fin F.count := Empty.elim
  let e : (Σ i, Fin (F.arity (L i))) ≃ A := Equiv.equivOfIsEmpty _ _
  have m := diagram (inputDiagram F L e)
  rwa [inputDiagram_eval,show (fun x : A → D => ∏ v, F.entry (L v) (fun i => x (e ⟨v,i⟩)))=1
      from funext fun _ => Fintype.prod_empty _] at m

theorem change {f : Table D A} (a : f ∈ on F A) (e : A ≃ B) :
    (fun x : B → D => f (x ∘ e)) ∈ on F B := by
  induction a using Submodule.span_induction with
  | mem f p =>
    obtain ⟨g,rfl⟩ := p
    exact (show (fun x : B → D => g.eval (x ∘ e))=(rename g e).eval from
      funext fun x => (eval_rename _ _ x).symm).symm ▸ diagram (rename g e)
  | zero => exact (on F B).zero_mem
  | add _ _ _ _ h k => exact (on F B).add_mem h k
  | smul z _ _ h => exact (on F B).smul_mem z h

def pair [Fintype A] [DecidableEq A] (f : Table D (A ⊕ B)) (g : Table D (A ⊕ C)) :
    Table D (B ⊕ C) := fun x => ∑ z : A → D,
      f (Sum.elim z (x ∘ Sum.inl)) * g (Sum.elim z (x ∘ Sum.inr))

theorem paired [Fintype A] [DecidableEq A] {f : Table D (A ⊕ B)} {g : Table D (A ⊕ C)}
    (a : f ∈ on F _) (b : g ∈ on F _) : pair f g ∈ on F _ := by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem f g p q =>
    obtain ⟨G,rfl⟩ := p
    obtain ⟨H,rfl⟩ := q
    rw [show pair G.eval H.eval=(join G H).eval from funext fun x => (eval_join G H x).symm]
    exact diagram _
  | zero_left g _ =>
    rw [show pair (0 : Table D (A ⊕ B)) g=0 by ext; simp [pair]]
    exact (on _ _).zero_mem
  | zero_right f _ =>
    rw [show pair f (0 : Table D (A ⊕ C))=0 by ext; simp [pair]]
    exact (on _ _).zero_mem
  | add_left f g h _ _ _ p q =>
    rw [show pair (f+g) h=pair f h+pair g h by ext; simp [pair,add_mul,Finset.sum_add_distrib]]
    exact (on _ _).add_mem p q
  | add_right f g h _ _ _ p q =>
    rw [show pair f (g+h)=pair f g+pair f h by ext; simp [pair,mul_add,Finset.sum_add_distrib]]
    exact (on _ _).add_mem p q
  | smul_left z f g _ _ p =>
    rw [show pair (z • f) g=z • pair f g by ext; simp [pair,Finset.mul_sum,mul_assoc]]
    exact (on _ _).smul_mem _ p
  | smul_right z f g _ _ p =>
    rw [show pair f (z • g)=z • pair f g by ext; simp [pair,Finset.mul_sum,mul_left_comm]]
    exact (on _ _).smul_mem _ p

end Holant.Framework.Spaces
