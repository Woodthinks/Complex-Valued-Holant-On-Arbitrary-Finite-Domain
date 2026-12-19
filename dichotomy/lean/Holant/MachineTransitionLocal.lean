import Holant.MachineTransitionVisits
import Holant.MachineRoutePanel

/-!
# Tables at the formal positions

A local table contains the admissible starts and one-step updates.
Their actual entries depend only on the indicated physical variables.
All candidate routes, including routes visiting a vertex several times,
read these same tables.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Routing Tour ClassicalSum Transitions

variable {X K I : Type} {n b d w : ℕ}

structure Local (X I : Type) (n b d : ℕ) (K : Type) where
  initial : End n → List (Key b d K)
  options : End n → End n → List (Key b d K)
  enter : End n → X → Option (Key b d K)
  action : End n → End n → X → Option (Key b d K)
  scope : End n → List I

namespace Local
variable (D : Local X I n b d K) (p : Tour.Path n)

def data : Visits X b d K p.steps where
  initial := D.initial (p.position 0)
  options i := D.options (p.position i) (p.position (finRotate _ i))
  enter := D.enter (p.position 0)
  action i := D.action (p.position i) (p.position (finRotate _ i))

variable [Field K] [DecidableEq K] (G : Guide n b)
def batch : Batch X := G.tests fun p => (D.data p).schedule.run.test
def Limited (w : ℕ) := ∀ p : Tour.Path n, p.Proper → G.Permits p →
  ∀ i, (((D.data p).schedule.run).names i).length ≤ w

theorem width (h : D.Limited G w) : (D.batch G).width w :=
  fun j => h (G.routeAt j) (G.good j).2 (G.permits (G.good j))

def places : (D.batch G).Query → List I
  | ⟨j,.inl _⟩ => D.scope ((G.routeAt j).position 0)
  | ⟨j,.inr (.inl i)⟩ => D.scope ((G.routeAt j).position i)
  | ⟨_,.inr (.inr _)⟩ => []

theorem small {m : ℕ} (h : ∀ s, (D.scope s).length ≤ m) :
    ∀ q, (D.places G q).length ≤ m := by
  rintro ⟨j,_|i|_⟩
  · exact h _
  · exact h _
  · exact Nat.zero_le _

def supported (x : X) : Prop :=
  (∀ u t, D.enter u x = some t → t ∈ D.initial u) ∧
  ∀ u v t, D.action u v x = some t → t ∈ D.options u v

omit [Field K] [DecidableEq K] in
theorem available {x : X} (h : D.supported x) : (D.data p).schedule.available x :=
  ⟨h.1 _,fun _ => h.2 _ _⟩

end Local

abbrev Site (U : Sorted (Routing.Alphabet w)) (n b d : ℕ) (K : Type) :=
  Local (Tuple (Routing.Alphabet w) U.sort) U.I n b d K

namespace Site
variable {U : Sorted (Routing.Alphabet w)} (D : Site U n b d K)
variable [Field K] [DecidableEq K] (V : Sorted (Routing.Alphabet w)) (G : Guide n b)

def panel (h : D.Limited G w) : Panel w where
  inputs := U
  lines := V
  batch := D.batch G
  narrow := D.width G h
  scope := D.places G

def Reads : Prop :=
  ∀ s (x y : Tuple (Routing.Alphabet w) U.sort), (∀ i ∈ D.scope s, x i = y i) →
    D.enter s x = D.enter s y ∧ ∀ t, D.action s t x = D.action s t y

theorem local_of_reads (r : Reads D) (h : D.Limited G w) : (panel D V G h).Local := by
  rintro ⟨j,_|i|_⟩ z x y a
  · have e := (r ((G.routeAt j).position 0) x y a).1
    exact congrArg (fun k => decide (k = some (((D.data (G.routeAt j)).schedule.run).key 0
      (z j 0)))) e
  · let p := G.routeAt j
    have e := (r (p.position i) x y a).2 (p.position (finRotate _ i))
    let Q := (D.data p).schedule.run
    let u := Q.key i.castSucc (z j i.castSucc)
    let v := Q.key i.succ (z j i.succ)
    exact congrArg (fun k : Option (Key b d K) => decide (k.bind (attach u) = some v)) e
  · rfl

end Site
end Holant.Oracle.Transfer
