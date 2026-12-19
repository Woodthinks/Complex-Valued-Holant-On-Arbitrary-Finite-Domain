import Holant.MachineAccess
import Holant.MachineOrbitIndex
import Holant.MachineInteger

/-!
# Polynomial access to variable finite sets

An index supplies a dense numbering for each input. A clock certifies
the length in unary. Individual elements, tuples, and tables are read
through their positions. The elements can belong to different types
at different inputs and need not have a common finite ambient set.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding

structure Index {X : Type} (A : X → Type) where
  length : X → ℕ
  slot : ∀ x, A x ≃ Fin (length x)

namespace Index

variable {X Y Z : Type} {A B : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word}

def pull (e : Index A) (a : Y → X) : Index (fun y => A (a y)) :=
  ⟨fun y => e.length (a y),fun y => e.slot (a y)⟩

def rename (e : Index A) (r : ∀ x, B x ≃ A x) : Index B :=
  ⟨e.length,fun x => (r x).trans (e.slot x)⟩

def ordinal (n : X → ℕ) : Index (fun x => Fin (n x)) := ⟨n,fun _ => Equiv.refl _⟩

def fixed (X J : Type) [Fintype J] : Index (fun _ : X => J) :=
  ⟨fun _ => Fintype.card J,fun _ => Fintype.equivFin J⟩

def inspect (e : Index A) (enc : X → Word) (s : (x : X) × A x) :=
  push (enc s.1) (unary (e.slot s.1 s.2).val)

def table (e : Index A) (x : X) (f : A x → Word) :=
  vector (fun i => f ((e.slot x).symm i))

abbrev Clock (e : Index A) (ε : Bool) (ok : Answer → Prop) (enc : X → Word) :=
  Unary ε ok enc e.length

def Item (e : Index A) (ε : Bool) (ok : Answer → Prop) (enc : X → Word)
    (v : ∀ x, A x) : Prop :=
  Unary ε ok enc (fun x => (e.slot x (v x)).val)

variable (e : Index A)

theorem origin : Builds ε ok (e.inspect enc) (fun s => enc s.1) :=
  Builds.first _ _

theorem element : (e.pull Sigma.fst).Item ε ok (e.inspect enc) (fun s => s.2) :=
  Builds.second _ _

theorem call {a : Y → X} {v : ∀ y, A (a y)} (ha : Builds ε ok code (fun y => enc (a y)))
    (hv : (e.pull a).Item ε ok code v) :
    Builds ε ok code (fun y => e.inspect enc ⟨a y,v y⟩) := ha.field hv

theorem input : Builds ε ok (atIndex enc e.length)
    (fun y => e.inspect enc ⟨y.1,(e.slot y.1).symm y.2⟩) := by
  apply (Builds.identity _).congr
  intro y
  simp [atIndex,inspect]

theorem tabulate {f : ∀ x, A x → Word}
    (h : e.Clock ε ok enc) (hf : Builds ε ok (e.inspect enc) (fun y => f y.1 y.2)) :
    Builds ε ok enc (fun x => e.table x (f x)) :=
  Builds.collect_vector (fun x i => f x ((e.slot x).symm i)) h
    (hf.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)

theorem lookup {f : ∀ x, A x → Word} {v : ∀ x, A x}
    (h : Builds ε ok enc (fun x => e.table x (f x))) (hv : e.Item ε ok enc v) :
    Builds ε ok enc (fun x => f x (v x)) := by
  apply (h.atPosition (fun x i => f x ((e.slot x).symm i)) (fun x => e.slot x (v x)) hv).congr
  intro x
  simp

variable {e} {v w : ∀ x, A x}

theorem Item.ordinal (h : e.Item ε ok enc v) :
    Unary ε ok enc (fun x => (e.slot x (v x)).val) := h

theorem Item.read (h : e.Item ε ok enc v) (a : Y → X)
    (ha : Builds ε ok code (fun y => enc (a y))) :
    (e.pull a).Item ε ok code (fun y => v (a y)) := h.ordinal.read a ha

theorem Item.cong (h : e.Item ε ok enc v) (p : ∀ x, v x = w x) :
    e.Item ε ok enc w := funext p ▸ h

theorem Item.eq (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    Known ε ok enc (fun x => v x = w x) :=
  (h.ordinal.eq g.ordinal).iff (fun x => by rw [← Fin.ext_iff,(e.slot x).injective.eq_iff])

theorem Item.choose {p : X → Prop} [∀ x, Decidable (p x)] (r : Known ε ok enc p)
    (h : e.Item ε ok enc v) (g : e.Item ε ok enc w) :
    e.Item ε ok enc (fun x => if p x then v x else w x) := by
  apply (r.choose h.ordinal g.ordinal).cong
  intro x
  dsimp only
  split <;> rfl

theorem Item.cases (p : X → Prop) (r : Known ε ok enc p)
    (h : (e.pull Subtype.val).Item ε ok (fun s : {x // p x} => enc s.val) (fun s => v s.val))
    (g : (e.pull Subtype.val).Item ε ok (fun s : {x // ¬p x} => enc s.val) (fun s => v s.val)) :
    e.Item ε ok enc v := Builds.cases p r h g

end Index
end Holant.Oracle
