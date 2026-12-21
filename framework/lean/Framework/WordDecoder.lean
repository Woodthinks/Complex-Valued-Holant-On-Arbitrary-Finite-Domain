import Framework.SplitHead
import Framework.OrdinaryDiagrams

/-! A decoder is specified on its prescribed incoming length. At length one an ordinary equality suffices. Appending a splitter exposes the next letter. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Glue

variable {D : Type} {m : ℕ} [Fintype D] [DecidableEq D]
variable (K : Alphabet (Word D m)) (a : 0<m)

def Decodes (j : Fin m) : Prop :=
  ∃ G : Diagram K (Unit ⊕ Place j), ∀ (x : Place j → D) (y : Place j → Word D m),
    G.eval (Sum.elim (fun _ => ⟨j,x⟩) y) = if y=single D a ∘ x then 1 else 0

def ends : Bool ≃ Unit ⊕ Fin 1 where
  toFun b := bif b then .inr 0 else .inl ()
  invFun := Sum.elim (fun _ => false) (fun _ => true)
  left_inv := by intro b;cases b <;> rfl
  right_inv := by
    intro x; cases x with
    | inl _ => rfl
    | inr i => rw [Subsingleton.elim i 0];rfl

theorem base : Decodes K a (one a) := by
  obtain ⟨G,k⟩ := Systems.wire K
  refine ⟨rename G ends,fun x y => ?_⟩
  erw [eval_rename,k]
  have h : (⟨one a,x⟩ : Word D m)=y (0:Fin 1) ↔ y=single D a ∘ x := by
    erw [single_word]
    constructor
    · intro t
      funext i
      change Fin 1 at i
      erw [Subsingleton.elim i 0]
      exact t.symm
    intro t
    exact (congrFun t 0).symm
  change (1 : Matrix (Word D m) (Word D m) ℂ) ⟨one a,x⟩ (y 0)=_
  rw [Matrix.one_apply]
  exact if_congr h rfl rfl

def rotate : Unit ⊕ Unit ⊕ Unit ≃ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inr (.inr u)
    | .inr (.inr u) => .inl u
  invFun
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inl u)
    | .inl u => .inr (.inr u)
  left_inv := by rintro (u|u|u) <;> rfl
  right_inv := by rintro (u|u|u) <;> rfl

def prepend (i : Step m) : (Unit ⊕ Unit) ⊕ Place i.val ≃ Unit ⊕ Place (nextSize i) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (pieces _).symm)

end Holant.Framework.Packing
