import Framework.Truncation

/-! Quotienting by equal truncations. The quotient order is defined by inclusion of the least representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 812000
noncomputable section
namespace Holant.Framework.Systems


variable {D : Type} [Fintype D] [DecidableEq D] {h : ℕ}

def agreement (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) : Setoid (System D) where
  r X Y := through h X=through h Y
  iseqv := ⟨fun _ => rfl,fun p => p.symm,fun p q => p.trans q⟩

def representative : Quotient (agreement D h) → Fixed D h :=
  Quotient.lift (fun X => ⟨P h X,earlier le_rfl _⟩)
    (fun _ _ p => Subtype.ext (congrArg generated p))

theorem injective : Function.Injective (representative (D := D) (h := h)) := by
  intro x y
  induction x,y using Quotient.inductionOn₂ with
  | _ C E =>
    intro t
    apply Quotient.sound
    change through h C=through h E
    exact (recover h C).symm.trans
      ((congrArg (through h) (show P h C=P h E from congrArg Subtype.val t)).trans (recover h E))

instance : PartialOrder (Quotient (agreement D h)) := PartialOrder.lift representative injective

def quotientIso (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) :
    Quotient (agreement D h) ≃o Fixed D h where
  toFun := representative
  invFun C := Quotient.mk _ C.val
  left_inv q := by
    obtain ⟨X,rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound (s := agreement D h) (show through h (P h X)=_ from recover h X)
  right_inv C := Subtype.ext C.property
  map_rel_iff' := Iff.rfl

def imageIso (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) :
    Quotient (agreement D h) ≃o Set.range (through (D := D) h) :=
  (quotientIso D h).trans (iso D h).symm

end Holant.Framework.Systems
