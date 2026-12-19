import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Basic

/-!
# Bounded auxiliary labels for a candidate route

There is one label per prefix. The label set is exactly the list of
reachable keys at that prefix, with duplicate keys removed. The keys
can be actual endpoint blocks and transfer maps, independent of a
choice of numbering on the quotient.
-/

set_option autoImplicit false
namespace Holant.Oracle.Routing

structure Test (X : Type) where
  steps : ℕ
  size : Fin (steps+1) → ℕ
  start : X → Fin (size 0) → Bool
  transition : ∀ i : Fin steps, X → Fin (size i.castSucc) → Fin (size i.succ) → Bool
  terminal : Fin (size (Fin.last steps)) → Bool

namespace Test
variable {X : Type} (T : Test X)
abbrev Tokens := ∀ i, Fin (T.size i)

def consistent (x : X) (z : T.Tokens) : Prop :=
  T.start x (z 0) = true ∧
    (∀ i : Fin T.steps, T.transition i x (z i.castSucc) (z i.succ) = true) ∧
    T.terminal (z (Fin.last T.steps)) = true

def accepts (x : X) : Prop := ∃ z, T.consistent x z

end Test

structure Plan (X A : Type) where
  steps : ℕ
  initial : List A
  next : Fin steps → A → List A
  enter : X → Option A
  act : Fin steps → X → A → Option A
  winning : A → Bool

namespace Plan
variable {X A : Type} (P : Plan X A)

def covered (x : X) :=
  (∀ u, P.enter x = some u → u ∈ P.initial) ∧
  (∀ i a b, P.act i x a = some b → b ∈ P.next i a)

def success (x : X) :=
  ∃ z : Fin (P.steps+1) → A, P.enter x = some (z 0) ∧
    (∀ i, P.act i x (z i.castSucc) = some (z i.succ)) ∧ P.winning (z (Fin.last P.steps)) = true

variable [DecidableEq A]

def levels : ℕ → List A
  | 0 => P.initial.dedup
  | j+1 => if h : j < P.steps then
      ((levels j).flatMap (P.next ⟨j,h⟩)).dedup else []

def names (i : Fin (P.steps+1)) := P.levels i.val

theorem names_start : P.names 0 = P.initial.dedup := rfl

theorem names_next (i : Fin P.steps) :
    P.names i.succ = ((P.names i.castSucc).flatMap (P.next i)).dedup := by
  simp [names,levels,i.isLt]

theorem nodup (i) : (P.names i).Nodup := by
  cases i using Fin.cases with
  | zero => exact List.nodup_dedup _
  | succ i => rw [names_next]; exact List.nodup_dedup _

def key (i) := (P.names i).get

theorem unique (i) : Function.Injective (P.key i) :=
  List.nodup_iff_injective_get.mp (P.nodup i)

def test : Test X where
  steps := P.steps
  size i := (P.names i).length
  start x k := decide (P.enter x = some (P.key 0 k))
  transition i x j k := decide (P.act i x (P.key i.castSucc j) = some (P.key i.succ k))
  terminal j := P.winning (P.key _ j)

theorem correct {x : X} (h : P.covered x) : P.test.accepts x ↔ P.success x := by
  constructor
  · rintro ⟨z,a,b,c⟩
    exact ⟨fun i => P.key i (z i),of_decide_eq_true a,fun i => of_decide_eq_true (b i),c⟩
  · rintro ⟨z,a,b,c⟩
    have ht (i) : z i ∈ P.names i := by
      induction i using Fin.induction with
      | zero => rw [names_start,List.mem_dedup]; exact h.1 _ a
      | succ i ih =>
        rw [names_next,List.mem_dedup,List.mem_flatMap]
        exact ⟨z i.castSucc,ih,h.2 i _ _ (b i)⟩
    choose t e using fun i => List.mem_iff_get.mp (ht i)
    have r (i) : P.key i (t i) = z i := e i
    refine ⟨t,decide_eq_true ?_,fun i => decide_eq_true ?_,?_⟩
    · exact a.trans (congrArg some (r 0).symm)
    · exact ((congrArg (P.act i x) (r i.castSucc)).trans (b i)).trans
        (congrArg some (r i.succ).symm)
    · exact (congrArg P.winning (r (Fin.last _))).trans c

end Plan
end Holant.Oracle.Routing
