import Holant.MachineRoutePack
import Holant.MachineRouteProgram
import Holant.MachineSorted
import Holant.MachineNumbering

/-!
# Numbering positions in a list of routes

Names have two coordinates, the route ordinal and a prefix ordinal.
Test jobs additionally distinguish initial, transition and terminal tests.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding

namespace Batch
variable {X : Type} (B : Batch X)

def slotCode (s : B.Slot) : Word := push (Tape.number s.1) (Tape.number s.2)
def taskCode {n : ℕ} : Task n → Word :=
  Tape.sumCode (fun _ => []) (Tape.sumCode Tape.number (fun _ => []))
def queryCode (q : B.Query) : Word := push (Tape.number q.1) (taskCode q.2)

theorem slot_unique : Function.Injective B.slotCode := by
  rintro ⟨j,i⟩ ⟨k,r⟩ h
  obtain ⟨a,b⟩ := push_eq.mp h
  have e : j = k := Tape.number_unique a
  subst k
  exact congrArg (Sigma.mk j) (Tape.number_unique b)

end Batch

variable {U : Type} {enc : U → Word} {X : U → Type} {x : ∀ u, X u → Word}
variable {B : ∀ u, Batch (X u)} {w : ℕ}

structure Readable (enc : U → Word) {X : U → Type} (x : ∀ u, X u → Word)
    (B : ∀ u, Batch (X u)) (w : ℕ) : Prop where
  count : Counts enc (fun u => (B u).count)
  trial : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (j : ∀ y, Fin (B (r y)).count),
    Computes src (fun y => enc (r y)) → Counts src (fun y => (j y).val) →
    Access src (fun y => x (r y)) (fun y => (B (r y)).trial (j y)) w

namespace Readable
variable (h : Readable enc x B w)
include h

theorem read {Y : Type} {src : Y → Word} (r : Y → U)
    (hr : Computes src (fun y => enc (r y))) :
    Readable src (fun y => x (r y)) (fun y => B (r y)) w where
  count := h.count.read r hr
  trial s j hs := h.trial (r ∘ s) j (hr.read _ hs)

theorem width (u) (j : Fin (B u).count) (i) : ((B u).trial j).size i ≤ w :=
  (h.trial (fun _ : Unit => u) (fun _ => j) (Builds.const (fun _ : Unit => []) (enc u))
    (.const _ j.val)).width () i

theorem jobs : Tape enc (fun u => Tape.array (B u).queryCode) (fun u => (B u).jobs) := by
  apply (Tape.range h.count).flatMap
  intro Y src r j hr hj
  have p := h.trial r j hr hj
  apply Tape.cons
  · exact hj.build.field (.const _ [false])
  apply Tape.append
  · apply (Tape.range p.steps).map
    intro Z code s i hs hi
    exact (hj.read _ hs).build.field ((Builds.const _ [true,false]).append hi.build)
  · apply Tape.singleton
    exact hj.build.field (.const _ [true,true])

theorem slots : Tape enc (fun u => Tape.array (B u).slotCode) (fun u => (B u).slots) := by
  apply (Tape.range h.count).flatMap
  intro Y src r j hr hj
  have p := h.trial r j hr hj
  apply (Tape.range (p.steps.add (.const _ 1))).map
  intro Z code s i hs hi
  exact (hj.read _ hs).build.field hi.build

theorem size {i : ∀ u, (B u).Slot} (hi : Tape enc (fun u => (B u).slotCode) i) :
    Counts enc (fun u => ((B u).trial (i u).1).size (i u).2) := by
  have a := h.trial id (fun u => (i u).1) (Builds.identity enc) hi.build.fst
  exact a.size id (fun u => (i u).2) (Builds.identity enc) hi.build.snd

end Readable
end Holant.Oracle.Routing
