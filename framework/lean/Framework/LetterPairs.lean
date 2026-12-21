import Mathlib.Data.Fintype.Option
import Framework.Letters

/-! The available line projectors supply arbitrary lists of paired
letters by disjoint union and permutation of the ordered outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
variable {D I A B : Type} [Fintype D] [Fintype I] [DecidableEq D]
variable {S : Letters D I} {F : Alphabet D} [Fintype A] [Fintype B]

def Has (S : Letters D I) (F : Alphabet D) (x : A → I) := S.word x ∈ on F A

theorem Has.reorder {x : A → I} {y : B → I} (h : S.Has F x) (e : A ≃ B)
    (t : y ∘ e=x) : S.Has F y := by
  have g := Spaces.change h e
  have r : (fun u : B → D => S.word x (u ∘ e)) = S.word y := by
    funext u
    rw [← t]
    exact e.prod_comp (fun i => S.U (u i) (y i))
  rw [r] at g
  exact g

omit [DecidableEq D] in
theorem word_concat (S : Letters D I) (x : A → I) (y : B → I) :
    S.word (Sum.elim x y) = Spaces.prod (S.word x) (S.word y) := by
  funext u
  rw [word,Fintype.prod_sum_type]
  rfl

theorem Has.append {x : A → I} {y : B → I} (h : S.Has F x) (k : S.Has F y) :
    S.Has F (Sum.elim x y) := by
  rw [Has,word_concat]
  exact product h k

def Projectors (S : Letters D I) (F : Alphabet D) : Prop :=
  ∀ i, S.Has F (fun j : Bool => if j then S.τ i else i)

theorem vacuum (S : Letters D I) (F : Alphabet D) [IsEmpty A] (x : A → I) :
    S.Has F x := by
  rw [Has,show S.word x=1 by ext; simp [word]]
  exact Spaces.empty _ _

def prepend (A : Type) : (Bool ⊕ (A ⊕ A)) ≃ (Option A ⊕ Option A) where
  toFun
    | .inl false => .inl none
    | .inl true => .inr none
    | .inr (.inl i) => .inl (some i)
    | .inr (.inr i) => .inr (some i)
  invFun
    | .inl none => .inl false
    | .inr none => .inl true
    | .inl (some i) => .inr (.inl i)
    | .inr (some i) => .inr (.inr i)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

theorem Projectors.free_pairs (p : S.Projectors F) (x : A → I) :
    S.Has F (pairs S.τ x) := by
  revert x
  apply Fintype.induction_empty_option (P := fun X _ => ∀ y : X → I, S.Has F (pairs S.τ y))
  case of_equiv =>
    intro A B _ e t
    let _ := Fintype.ofEquiv B e.symm
    intro x
    refine (t (x ∘ e)).reorder (Equiv.sumCongr e e) ?_
    funext a;cases a <;> rfl
  case h_empty => exact fun _ => vacuum _ _ _
  case h_option =>
    intro A _ t x
    refine ((p (x none)).append (t (x ∘ some))).reorder (prepend A) ?_
    funext a
    rcases a with ((_|_)|(_|_)) <;> rfl

end Holant.Framework.Letters
