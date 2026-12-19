import Holant.MachineRouteTest
import Holant.ClassicalLocal

/-!
# All auxiliary equations for the list of candidate routes

There is one start, one terminal and one transition per step. Their
conjunction uses separate auxiliary coordinates on different routes.
The projection onto physical choices therefore tests all routes at
once and never multiplies their numbers of witnesses.
-/

set_option autoImplicit false
namespace Holant.Oracle.Routing
open Transitions ClassicalSum

structure Batch (X : Type) where
  count : ℕ
  trial : Fin count → Test X

namespace Batch
variable {X : Type} (B : Batch X)

abbrev Tokens := ∀ j, (B.trial j).Tokens
abbrev Slot := Σ j, Fin ((B.trial j).steps+1)
abbrev Task (n : ℕ) := Unit ⊕ Fin n ⊕ Unit
abbrev Query := Σ j, Task (B.trial j).steps

def start (j : Fin B.count) : B.Query := ⟨j,.inl ()⟩
def mid (j) (i : Fin (B.trial j).steps) : B.Query := ⟨j,.inr (.inl i)⟩
def last (j : Fin B.count) : B.Query := ⟨j,.inr (.inr ())⟩

def jobs : List B.Query :=
  (List.finRange B.count).flatMap fun j =>
    B.start j :: ((List.finRange (B.trial j).steps).map (B.mid j) ++ [B.last j])

def slots : List B.Slot :=
  (List.finRange B.count).flatMap fun j =>
    (List.finRange ((B.trial j).steps+1)).map (Sigma.mk j)

theorem full (q : B.Query) : q ∈ B.jobs := by
  rcases q with ⟨j,z⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,by simp,?_⟩
  rcases z with _|i|_
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

theorem all_slots (i : B.Slot) : i ∈ B.slots :=
  List.mem_flatMap.mpr ⟨i.1,by simp,List.mem_map.mpr ⟨i.2,by simp,rfl⟩⟩

def check (x : X) (z : B.Tokens) : B.Query → Bool
  | ⟨j,.inl _⟩ => (B.trial j).start x (z j 0)
  | ⟨j,.inr (.inl i)⟩ => (B.trial j).transition i x (z j i.castSucc) (z j i.succ)
  | ⟨j,.inr (.inr _)⟩ => (B.trial j).terminal (z j (Fin.last _))

theorem all_iff (x : X) (z : B.Tokens) :
    (∀ q, B.check x z q = true) ↔ ∀ j, (B.trial j).consistent x (z j) := by
  constructor
  · exact fun h j => ⟨h (B.start j),fun i => h (B.mid j i),h (B.last j)⟩
  · rintro h ⟨j,_|i|_⟩
    · exact (h j).1
    · exact (h j).2.1 i
    · exact (h j).2.2

theorem project (x : X) :
    (∃ z, ∀ q, B.check x z q = true) ↔ ∀ j, (B.trial j).accepts x := by
  constructor
  · rintro ⟨z,h⟩ j
    exact ⟨z j,(B.all_iff x z).mp h j⟩
  · intro h
    choose z hz using (show ∀ j, ∃ z, (B.trial j).consistent x z from h)
    exact ⟨z,(B.all_iff x z).mpr hz⟩

variable {I : Type} {D : I → Type} [DecidableEq I] (L : Learning.Catalog D) (base : Row D)
variable (scope : B.Query → List I) (physical : Row D → X) (aux : Row D → B.Tokens)

def node (q : B.Query) : Constraint D :=
  Constraint.bounded L base (scope q) (fun y => B.check (physical y) (aux y) q)

def tasks (i : Fin B.jobs.length) : Constraint D := B.node L base scope physical aux (B.jobs.get i)

theorem tasks_iff (y : Row D) :
    (∀ i, (B.tasks L base scope physical aux i).test y = true) ↔
      ∀ q, B.check (physical y) (aux y) q = true := by
  constructor
  · intro h q
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (B.full q)
    exact h i
  · exact fun h _ => h _

end Batch
end Holant.Oracle.Routing
