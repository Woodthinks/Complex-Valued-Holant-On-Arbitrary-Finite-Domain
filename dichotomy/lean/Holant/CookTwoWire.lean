import Holant.CookWeighted

/-!
# Closed directed two-wire diagrams

The permutation identifies the outgoing port at each gate with one
incoming port of a gate. The polynomial-time interface supplies the
number of gates, each gate label, and the two images under that
permutation. It allows a fixed finite alphabet of gate matrices.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle

structure TwoWire (L : Type) where
  n : ℕ
  label : Fin n → L
  wire : Equiv.Perm (Fin n × Bool)

namespace TwoWire

variable {X L D : Type}

abbrev Gate (D : Type) := Matrix (D × D) (D × D) ℂ

def withId [DecidableEq D] (T : Gate D) (b : Bool) : Gate D := if b then T else 1

def value [Fintype D] (C : TwoWire L) (T : L → Gate D) :=
  ∑ x : Fin C.n × Bool → D, ∏ i, T (C.label i)
      (x (i,false),x (i,true)) (x (C.wire (i,false)),x (C.wire (i,true)))

structure Available (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (C : X → TwoWire L) :
    Prop where
  order : Unary ε ok enc (fun x => (C x).n)
  tag : Known ε ok (atIndex enc (fun x => (C x).n)) (fun y => (C y.1).label y.2)
  next : ∀ b, Unary ε ok (atIndex enc (fun x => (C x).n))
      (fun y => ((C y.1).wire (y.2,b)).1.val)
  side : ∀ b, Known ε ok (atIndex enc (fun x => (C x).n))
      (fun y => ((C y.1).wire (y.2,b)).2)

def Solver [Fintype D] (ε : Bool) (ok : Answer → Prop) (P : Presentation ℂ)
    (T : L → Gate D) : Prop :=
  ∀ {X : Type} {enc : X → Word} (C : X → TwoWire L), Available ε ok enc C →
    Exact ε ok enc P.basis P.map (fun x => (C x).value T)

variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {C : X → TwoWire L}

theorem Available.read {Y : Type} {code : Y → Word} (h : Available ε ok enc C)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Available ε ok code (fun y => C (a y)) := by
  let n := fun y => (C (a y)).n
  let m := fun x => (C x).n
  let d := fun p : Range n => (⟨a p.1,p.2⟩ : Range m)
  have b : Builds ε ok (atIndex code n) (fun p => atIndex enc m (d p)) :=
    (ha.atBase n).field (Unary.index code n)
  exact ⟨h.order.read a ha,h.tag.read d b,fun i => (h.next i).read d b,
    fun i => (h.side i).read d b⟩

end TwoWire
end Holant.Cook
