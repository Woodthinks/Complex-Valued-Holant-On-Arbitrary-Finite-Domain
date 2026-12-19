import Holant.MachineRouteLabels

/-!
# Scopes of the auxiliary equations

A terminal or an initial check touches one prefix. A transition touches
two consecutive prefixes. Physical data and auxiliary data have disjoint
names, even when two visits use the same physical coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding Transitions ClassicalSum

namespace Batch
variable {X : Type} (B : Batch X)

def watch : B.Query → List B.Slot
  | ⟨j,.inl _⟩ => [⟨j,0⟩]
  | ⟨j,.inr (.inl i)⟩ => [⟨j,i.castSucc⟩,⟨j,i.succ⟩]
  | ⟨j,.inr (.inr _)⟩ => [⟨j,Fin.last _⟩]

theorem watch_length (q : B.Query) : (B.watch q).length ≤ 2 := by
  rcases q with ⟨_,_|_|_⟩ <;> simp [watch]

theorem watch_eq (x : X) (q : B.Query) (v z : B.Tokens)
    (h : ∀ s ∈ B.watch q, v s.1 s.2 = z s.1 s.2) :
    B.check x v q = B.check x z q := by
  rcases q with ⟨j,_|i|_⟩
  · exact congrArg ((B.trial j).start x) (h ⟨j,0⟩ List.mem_cons_self)
  · exact congrArg₂ ((B.trial j).transition i x)
      (h ⟨j,i.castSucc⟩ List.mem_cons_self) (h ⟨j,i.succ⟩ (by simp [watch]))
  · exact congrArg (B.trial j).terminal (h ⟨j,Fin.last _⟩ List.mem_cons_self)

end Batch

variable {U : Type} {enc : U → Word} {X : U → Type} {x : ∀ u, X u → Word}
variable {B : ∀ u, Batch (X u)} {w : ℕ}

theorem Readable.watch (h : Readable enc x B w) {q : ∀ u, (B u).Query}
    (hq : Tape enc (fun u => (B u).queryCode) q) :
    Tape enc (fun u => Tape.array (B u).slotCode)
      (fun u => (B u).watch (q u)) := by
  let j := fun u => (q u).1
  have hj : Counts enc (fun u => (j u).val) := hq.build.fst
  have p := h.trial id j (.identity _) hj
  have r : Tape enc (fun _ => Tape.sumCode (fun _ : Unit => [])
      (Tape.sumCode Tape.number (fun _ : Unit => []))) (fun u => (q u).2) := hq.build.snd
  change Tape enc (fun u => Tape.array (B u).slotCode)
    (fun u => (B u).watch ⟨j u,(q u).2⟩)
  apply r.splitSum
  · intro Y src s t hs _ he
    simp only [he,Batch.watch]
    apply Tape.singleton
    exact (hj.read _ hs).field (.const _ [])
  · intro Y src s t hs ht he
    apply ht.splitSum
    · intro Z code a i ha hi eg
      have k := hs.read a ha
      simp only [he,eg,Batch.watch]
      apply Tape.cons
      · exact (hj.read _ k).field hi.build
      apply Tape.singleton
      exact (hj.read _ k).field (hi.finite.add (.const _ 1))
    · intro Z code a i ha _ eg
      have k := hs.read a ha
      simp only [he,eg,Batch.watch]
      apply Tape.singleton
      exact (hj.read _ k).field (p.steps.read _ k)

end Holant.Oracle.Routing
