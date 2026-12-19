import Holant.MachineScopeSize

/-!
# Polynomial time for mixed register contractions

Only numbering, incidence and local ket values are computational
assumptions. Projective eigenlines prove the quadratic property.
The stack machine itself uses neither a Gaussian elimination oracle
nor an oracle for the group structure or the dual state.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Quadratic.Mixed
variable {X : Type} {enc : X → Word} {d b : ℕ} {L K : X → Type} [∀ x, Field (K x)]
variable {F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b} {s : ∀ x, Numbering (F x)} {e : Index K}

structure Rendered (enc : X → Word) {L K : X → Type} [∀ x, Field (K x)] (e : Index K)
    {F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b} (s : ∀ x, Numbering (F x))
    : Prop extends Numbered enc s where
  gates : Counts enc (fun x => (F x).v)
  arity : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (F (r y)).v),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (F (r y)).r (i y))
  input : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (F (r y)).v)
    (j : ∀ y, Fin ((F (r y)).r (i y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (j y).val) →
    Counts code (fun y => (RegisterFrame.wire (F (r y)) (i y) (j y)).val)
  ket : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (F (r y)).v),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Entries code (fun y => (s (r y)).schema) (e.pull r)
      (fun y x => (F (r y)).ket (i y) (read (F (r y)).p x (i y)))

namespace Rendered
local instance alphabet {U V : Type} [Field V] {F : Quadratic.Mixed.Frame U V d b}
    (s : Numbering F) (i : s.schema.I) : AddCommGroup (s.schema.D i) := F.dg i

variable (h : Rendered enc e s)
include h

theorem factors :
    Factors enc (fun x => (s x).schema) e (fun x => RegisterFrame.factor (F x)) b where
  count := h.gates
  short x i := RegisterFrame.length (F x) i
  scope := by
    intro Y code r i hr hi
    change Tape code (fun y => Tape.array (s (r y)).schema.name)
      (fun y => RegisterFrame.scope (F (r y)) (i y))
    unfold RegisterFrame.scope
    apply Tape.map (a := fun y => Tape.number (n := (F (r y)).r (i y)))
    · apply (Tape.range (h.arity r i hr hi)).filter
      intro Z src q j hq hj
      have hw := h.input (r ∘ q) (fun z => i (q z)) j (hr.read _ hq) (hi.read _ hq) hj
      have ht := h.size (r ∘ q) (fun z => RegisterFrame.wire (F (r (q z))) (i (q z)) (j z))
        (hr.read _ hq) hw
      exact ((Unary.const _ 1).lt ht).decide
    · intro Z src q j hq hj
      exact h.input (r ∘ q) (fun z => i (q z)) j (hr.read _ hq) (hi.read _ hq) hj
  value := h.ket

variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)] {p : X → ℕ}
variable [∀ x, CharP (K x) (p x)]
theorem compute (g : e.RingOps false (fun _ => True) enc) (hp : ∀ x, d < p x) :
    e.Item false (fun _ => True) enc (fun x => (F x).compute) := by
  have m := h.factors.total g h.catalog h.start (p := p) (fun x i =>
    ((F x).hd i).trans_lt (hp x))
  exact m.cong fun x => (F x).compute_correct.symm

end Rendered
end Holant.Oracle
