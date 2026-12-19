import Holant.ManyTensor
import Holant.ClassicalArena
import Holant.PlacementTurn

/-! Regroup the incidence placements of a closed network into
the outgoing edge placement and its dual. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Many.Local
open Matrix Pauli Pauli.Change Pauli.Assembly Cook.Directed Cook.Directed.Bundle Finset
open scoped Classical Kronecker
variable {C D W E : Type} {I : W → Type} [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (pin : (Σ v,I v) ≃ E × Bool)
    (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)

def Faces (R U : Placement C D D) (b : Bool) : Prop :=
  ∃ t : Match U.bundle R.bundle, ∀ x y,
    U.view (pull t x) (pull t y) = if b then R.view y x else R.view x y

def Tied : Prop :=
  ∀ p : Σ v, I v, Faces (P (pin p).1) (Q p.1 p.2) (pin p).2

def flatPort (c : C) : (arena (fun v => arena (Q v))).bundle.port c ≃
    Σ p : (Σ v, I v), (Q p.1 p.2).bundle.port c where
  toFun u := ⟨⟨u.1.val,u.2.1.val⟩,u.2.2⟩
  invFun p := ⟨⟨p.1.1,mem_univ _⟩,⟨⟨p.1.2,mem_univ _⟩,p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splitPort (c : C) : (Σ a : E × Bool, (P a.1).bundle.port c) ≃
    ((arena P).pair (arena P).dual).bundle.port c where
  toFun u := if u.1.2 then Sum.inr ⟨⟨u.1.1,mem_univ _⟩,u.2⟩
    else Sum.inl ⟨⟨u.1.1,mem_univ _⟩,u.2⟩
  invFun := Sum.elim (fun x => ⟨(x.1.val,false),x.2⟩) (fun x => ⟨(x.1.val,true),x.2⟩)
  left_inv := by rintro ⟨⟨e,_|_⟩,u⟩ <;> rfl
  right_inv := by rintro (a|a) <;> rfl

theorem incidence_order (h : Tied pin P Q) :
    Placement.Order ((arena P).pair (arena P).dual) (arena (fun v => arena (Q v)))
      (layout pin) := by
  choose t ht using h
  let p : Match (arena (fun v => arena (Q v))).bundle ((arena P).pair (arena P).dual).bundle :=
    fun c => (flatPort Q c).trans ((Equiv.sigmaCongr pin
      (β₂ := fun a => (P a.1).bundle.port c) (fun a => t a c)).trans (splitPort P c))
  refine ⟨p,fun x y => ?_⟩
  let read := fun (x : State ((arena P).pair (arena P).dual).bundle D) (a : E × Bool) =>
    (fun c u => x c (splitPort P c ⟨a,u⟩) : State (P a.1).bundle D)
  funext v i
  have ha (a : E × Bool) :
      (if a.2 then (P a.1).view (read y a) (read x a) else (P a.1).view (read x a) (read y a)) =
      (if a.2 then (((arena P).pair (arena P).dual).view x y).2 a.1
        else (((arena P).pair (arena P).dual).view x y).1 a.1) := by
    rcases a with ⟨e,_|_⟩
    · rfl
    · change (P e).view (read y (e,true)) (read x (e,true)) =
        (P e).basis (flip (P e).exit (read x (e,true)) (read y (e,true)))
      rw [Placement.exit_flip]
      rfl
  exact (ht ⟨v,i⟩ (read x _) (read y _)).trans (ha _)

end Holant.Many.Local
