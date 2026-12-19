import Holant.MachineRouteCode

/-!
# Simultaneous testing of a family of routes

The global tuple is queried only at the auxiliary positions attached
to the current job. No other token is part of that job's relation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding

variable {U : Type} {enc : U → Word} {X : U → Type} {x : ∀ u, X u → Word}
variable {B : ∀ u, Batch (X u)} {w : ℕ}

def TokenAccess (enc : U → Word) {X : U → Type} (B : ∀ u, Batch (X u))
    (z : ∀ u, (B u).Tokens) :=
  ∀ {Y : Type} {src : Y → Word} (r : Y → U) (j : ∀ y, Fin (B (r y)).count)
    (i : ∀ y, Fin (((B (r y)).trial (j y)).steps+1)),
    Computes src (fun y => enc (r y)) → Counts src (fun y => (j y).val) →
    Counts src (fun y => (i y).val) → Counts src (fun y => (z (r y) (j y) (i y)).val)

theorem Readable.check (h : Readable enc x B w) {v : ∀ u, X u} {z : ∀ u, (B u).Tokens}
    {q : ∀ u, (B u).Query} (hv : Tape enc x v) (hz : TokenAccess enc B z)
    (hq : Tape enc (fun u => (B u).queryCode) q) :
    Tests enc (fun u => (B u).check (v u) (z u) (q u)) := by
  let j := fun u => (q u).1
  have hj : Counts enc (fun u => (j u).val) := hq.build.fst
  have p := h.trial id j (.identity _) hj
  have r : Tape enc (fun _ => Tape.sumCode (fun _ : Unit => [])
      (Tape.sumCode Tape.number (fun _ : Unit => []))) (fun u => (q u).2) := hq.build.snd
  apply Tape.bool
  change Tape enc (fun _ => Tape.bit) (fun u => (B u).check (v u) (z u) ⟨j u,(q u).2⟩)
  apply r.splitSum
  · intro Y src s t hs _ he
    have h0 := hz s _ (fun _ => 0) hs (hj.read _ hs) (.const _ 0)
    apply (Tape.of_bool (p.start s _ _ hs (hv.read _ hs) h0)).cong
    intro y
    rw [he]
    rfl
  · intro Y src s t hs ht he
    apply ht.splitSum
    · intro Z code a i ha hi eg
      have k := hs.read a ha
      have l := hz (s ∘ a) _ (fun b => (i b).castSucc) k (hj.read _ k) hi.finite
      have b := hz (s ∘ a) _ (fun b => (i b).succ) k (hj.read _ k) (hi.finite.add (.const _ 1))
      apply (Tape.of_bool (p.transition (s ∘ a) i _ _ _ k hi.finite (hv.read _ k) l b)).cong
      intro y
      rw [he,eg]
      rfl
    · intro Z code a i ha _ eg
      have k := hs.read a ha
      have b := hz (s ∘ a) _ (fun _ => Fin.last _) k (hj.read _ k) (p.steps.read _ k)
      apply (Tape.of_bool (p.terminal (s ∘ a) _ k b)).cong
      intro y
      rw [he,eg]
      rfl

end Holant.Oracle.Routing
