import Holant.CookTwoWire

/-!
# Typed directed diagrams

A bundle specifies a finite set of slots on each wire type. Every gate
has one incoming and one outgoing copy of that bundle. Its matrix entries
are read in the bilinear convention. The wire permutation maps an outgoing
slot to an incoming one of the same type. Self-connections are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Known

variable {X Y Z : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem bind {f : X → Y} (h : Known ε ok enc f) (k : Y → X → Z)
    (hk : ∀ i, Known ε ok enc (k i)) : Known ε ok enc (fun x => k (f x) x) := by
  intro S code a ha out p
  apply h a ha out
  intro y
  apply hk y (fun s : {s // f (a s) = y} => a s.val) (ha.pullback Subtype.val)
  intro z
  apply (p z).pullback
    (fun s : {s : {s // f (a s) = y} // k y (a s.val) = z} =>
      ⟨s.val.val, by exact (congrArg (fun j => k j (a s.val.val)) s.val.property).trans s.property⟩)

end Holant.Oracle.Known

namespace Holant.Cook.Directed
open Oracle

structure Bundle (C : Type) where
  port : C → Type
  [finite : ∀ c, Fintype (port c)]
  [dec : ∀ c, DecidableEq (port c)]

attribute [instance] Bundle.finite Bundle.dec

variable {C L H D X : Type} {A : Bundle C}

abbrev State (A : Bundle C) (D : Type) := (c : C) → A.port c → D
abbrev Gate (A : Bundle C) (D : Type) := Matrix (State A D) (State A D) ℂ

structure Net (A : Bundle C) (L : Type) where
  n : ℕ
  label : Fin n → L
  wire : ∀ c, Equiv.Perm (Fin n × A.port c)

namespace Net
variable (G : Net A L)

def output (x : Fin G.n → State A D) (i : Fin G.n) : State A D :=
  fun c p => x (G.wire c (i,p)).1 c (G.wire c (i,p)).2

def retag (k : L → H) : Net A H := ⟨G.n,fun i => k (G.label i),G.wire⟩

variable [Fintype C] [DecidableEq C] [Fintype D]

def value (T : L → Gate A D) : ℂ :=
  ∑ x : Fin G.n → State A D, ∏ i, T (G.label i) (x i) (G.output x i)

theorem value_retag (k : L → H) (T : H → Gate A D) :
    (G.retag k).value T = G.value (fun i => T (k i)) := rfl

end Net

structure Available (ε : Bool) (ok : Answer → Prop) (enc : X → Word)
    (G : X → Net A L) : Prop where
  order : Unary ε ok enc (fun x => (G x).n)
  tag : Known ε ok (atIndex enc (fun x => (G x).n)) (fun y => (G y.1).label y.2)
  next : ∀ c p, Unary ε ok (atIndex enc (fun x => (G x).n))
      (fun y => ((G y.1).wire c (y.2,p)).1.val)
  side : ∀ c p, Known ε ok (atIndex enc (fun x => (G x).n))
      (fun y => ((G y.1).wire c (y.2,p)).2)

variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {G : X → Net A L}

namespace Available

variable (h : Available ε ok enc G) {Y : Type} {code : Y → Word}
include h

theorem read (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Available ε ok code (fun y => G (a y)) := by
  let n := fun y => (G (a y)).n
  let m := fun x => (G x).n
  let d := fun p : Range n => (⟨a p.1,p.2⟩ : Range m)
  have b : Builds ε ok (atIndex code n) (fun p => atIndex enc m (d p)) :=
    (ha.atBase n).field (Unary.index code n)
  exact ⟨h.order.read a ha,h.tag.read d b,fun c i => (h.next c i).read d b,
    fun c i => (h.side c i).read d b⟩

theorem label (a : Y → X) (i : (y : Y) → Fin (G (a y)).n)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) :
    Known ε ok code (fun y => (G (a y)).label (i y)) :=
  h.tag.read (fun y => ⟨a y,i y⟩) (ha.field hi)

theorem wire (c : C) (a : Y → X) (i : (y : Y) → Fin (G (a y)).n) (p : Y → A.port c)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) (hp : Known ε ok code p) :
    Unary ε ok code (fun y => ((G (a y)).wire c (i y,p y)).1.val) ∧
    Known ε ok code (fun y => ((G (a y)).wire c (i y,p y)).2) := by
  have e := ha.field hi
  exact ⟨hp.branch (fun u y => Encoding.unary ((G (a y)).wire c (i y,u)).1.val)
    (fun u => (h.next c u).read (fun y => ⟨a y,i y⟩) e),
    hp.bind (fun u y => ((G (a y)).wire c (i y,u)).2)
    (fun u => (h.side c u).read (fun y => ⟨a y,i y⟩) e)⟩

theorem retag (k : L → H) : Available ε ok enc (fun x => (G x).retag k) :=
  ⟨h.order,h.tag.map k,h.next,h.side⟩

end Available

variable [Fintype C] [DecidableEq C] [Fintype D] {R : Presentation ℂ}

def Solver (ε : Bool) (ok : Answer → Prop) (R : Presentation ℂ) (T : L → Gate A D) : Prop :=
  ∀ {X : Type} {enc : X → Word} (G : X → Net A L), Available ε ok enc G →
    Exact ε ok enc R.basis R.map (fun x => (G x).value T)

theorem Solver.retag {T : L → Gate A D} (s : Solver ε ok R T) (k : H → L) :
    Solver ε ok R (fun i => T (k i)) := by
  intro Y code J hJ
  exact s _ (hJ.retag k)

end Holant.Cook.Directed
