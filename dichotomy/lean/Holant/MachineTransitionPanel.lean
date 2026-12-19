import Holant.MachineTransitionAccess
import Holant.MachineRouteSum

/-!
# Route tables as an input to the elimination algorithm

At an actual transition only one vertex scope and two adjacent prefix
keys are read. The decision to retain an entire candidate is made
without consulting the current physical assignment.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Tour Routing ClassicalSum

variable {U : Type} {enc : U → Word} {K : U → Type} {e : Index K}
variable [∀ u, Field (K u)] [∀ u, DecidableEq (K u)]
variable {n : U → ℕ} {b d w m : ℕ} {A B : U → Sorted (Routing.Alphabet w)}
variable {G : ∀ u, Guide (n u) b} {T : ∀ u, Site (A u) (n u) b d (K u)}

structure Prepared (enc : U → Word) {K : U → Type} (e : Index K)
    (A B : U → Sorted (Routing.Alphabet w)) {n : U → ℕ} (G : ∀ u, Guide (n u) b)
    (T : ∀ u, Site (A u) (n u) b d (K u)) (m : ℕ) : Prop where
  inputs : Catalogued enc (fun u => (A u).schema) w
  lines : Catalogued enc (fun u => (B u).schema) w
  guided : Guided enc G
  tables : Locally enc (fun u => (A u).schema.row) e T
  short : ∀ u i, (Local.scope (T u) i).length ≤ m
  places : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (s : ∀ y, End (n (r y))),
    Computes src (fun y => enc (r y)) → Tape src (fun _ => endCode) s →
    Tape src (fun y => Tape.array (A (r y)).name) (fun y => Local.scope (T (r y)) (s y))

namespace Prepared
variable (h : Prepared enc e A B G T m)
include h

theorem scope {q : ∀ u, ((T u).batch (G u)).Query}
    (hq : Tape enc (fun u => ((T u).batch (G u)).queryCode) q) :
    Tape enc (fun u => Tape.array (A u).name) (fun u => (T u).places (G u) (q u)) := by
  let j := fun u => (q u).1
  have hj : Counts enc (fun u => (j u).val) := hq.build.fst
  have p := h.guided.route (j := j) hj
  have t : Tape enc (fun _ => Tape.sumCode (fun _ : Unit => [])
      (Tape.sumCode Tape.number (fun _ : Unit => []))) (fun u => (q u).2) := hq.build.snd
  change Tape enc (fun u => Tape.array (A u).name)
    (fun u => (T u).places (G u) ⟨j u,(q u).2⟩)
  apply t.splitSum
  · intro Y src s _ hs _ he
    simp only [he,Local.places]
    exact h.places s _ hs (p.position s (fun _ => 0) hs (.const _ 0))
  · intro Y src s _ hs ht he
    apply ht.splitSum
    · intro Z code a i ha hi eg
      have k := hs.read a ha
      simp only [he,eg,Local.places]
      exact h.places (s ∘ a) _ k (p.position (s ∘ a) i k hi.finite)
    · intro Z code a i _ _ eg
      simp only [he,eg,Local.places]
      exact Tape.nil _ _

omit [∀ u, Field (K u)] [∀ u, DecidableEq (K u)] in
theorem read {Y : Type} {src : Y → Word} (r : Y → U)
    (hr : Computes src (fun y => enc (r y))) :
    Prepared src (e.pull r) (fun y => A (r y)) (fun y => B (r y))
      (fun y => G (r y)) (fun y => T (r y)) m where
  inputs := h.inputs.read r hr
  lines := h.lines.read r hr
  guided := h.guided.read r hr
  tables := h.tables.read r hr
  short y := h.short (r y)
  places s i hs := h.places (r ∘ s) i (hr.read _ hs)

theorem presented (f : e.RingOps false (fun _ => True) enc)
    (a : ∀ u, (T u).Limited (G u) w) :
    Presented enc (fun u => Site.panel (T u) (B u) (G u) (a u)) m where
  inputs := h.inputs
  lines := h.lines
  routes := h.tables.readable h.guided f a
  small u := (T u).small (G u) (h.short u)
  scope r _ hr hq := (h.read r hr).scope hq

end Prepared
end Holant.Oracle.Transfer
