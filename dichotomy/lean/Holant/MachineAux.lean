import Holant.MachineJoin
import Holant.MachineEvaluation
import Holant.ClassicalAux

/-! Two passes with an existential auxiliary projection. The first
weighted pass leaves its support certificate for the second conjunction.
No witnesses are counted in the auxiliary positions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
variable {X : Type} {enc : X → Word} {S : X → Schema}
variable {d : ℕ} {n r : X → ℕ} {v : ∀ x, Row (S x).D}
variable {p : ∀ x, Finset (S x).I} {q : ∀ x, Search (S x).D}
variable {cs : ∀ x, Fin (n x) → Constraint (S x).D} {bs : ∀ x, Fin (r x) → Constraint (S x).D}
variable {is js : ∀ x, List (S x).I}

theorem Searchable.forget (a : Searchable enc S q) (g : Catalogued enc S d)
    (hp : Tape enc (fun x => (S x).subset) p) :
    Searchable enc S (fun x => ClassicalSum.forget (p x) (q x)) := by
  intro Y code r w hr hw
  have h := g.read r hr
  have k : Tape code (fun y => (S (r y)).pins)
      (fun y i => if i ∈ p (r y) then none else w y i) := by
    apply h.pins
    intro Z src t i ht hi
    have z := h.read t ht
    exact Tape.choose (z.member (hp.read _ (hr.read t ht)) hi) (.none _ _)
      (z.pin (hw.read _ ht) hi)
  apply (a r _ hr k).mapOption
  exact fun s _ hs hv => (h.read s hs).fill (hw.read _ hs) hv

variable {K : X → Type} {e : Index K} [∀ x, Field (K x)]
variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
variable {f w : ∀ x, Row (S x).D → K x}
variable (g : Catalogued enc S d) (b : e.RingOps false (fun _ => True) enc)
variable (a : Entries enc S e f) (m : ℕ)
include g b a

theorem Entries.cache (h : Searchable enc S q)
    (hi : Tape enc (fun x => Tape.array (S x).name) is) :
    TestAccess enc S (fun x => Constraint.view (S x).L
      (ClassicalSum.compute (S x).L m (q x) (f x) (is x))) := by
  simp only [← Evaluating.decode_build]
  apply g.view
  exact (a.build g b m (q := q) @h hi).snd

theorem Entries.afterCompute (h : Searchable enc S q)
    (hi : Tape enc (fun x => Tape.array (S x).name) is) :
    Entries enc S e (fun x =>
      (ClassicalSum.compute (S x).L m (q x) (f x) (is x)).entry.run (f x)) := by
  simp only [← Evaluating.decode_build]
  exact a.program g b (a.build g b m (q := q) @h hi).fst

theorem Entries.withAux (hv : Tape enc (fun x => (S x).row) v) (hc : Constraints enc S cs)
    (hi : Tape enc (fun x => Tape.array (S x).name) is) (hb : Constraints enc S bs)
    (hp : Tape enc (fun x => (S x).subset) p)
    (hw : Entries enc S e w) (hj : Tape enc (fun x => Tape.array (S x).name) js) :
    e.Item false (fun _ => True) enc (fun x => ClassicalSum.withAux (S x).L m (v x)
      (cs x) (f x) (is x) (bs x) (p x) (w x) (js x)) := by
  let A := fun x => Constraint.withBase (Constraint.universal (v x)) (cs x)
  let R := fun x => Constraint.joinAll (S x).L m (A x)
  let B := fun x => Constraint.withBase
    (Constraint.view (S x).L (ClassicalSum.compute (S x).L m (R x) (f x) (is x))) (bs x)
  let T := fun x => Constraint.joinAll (S x).L m (B x)
  have s : Searchable enc S R := hc.join (g.universal hv) g m
  have z := a.cache g b m (q := R) @s hi
  have t : Searchable enc S T := hb.join z g m
  exact (hw.afterCompute g b m (q := fun x => ClassicalSum.forget (p x) (T x))
    (t.forget g hp) hj).get hv

end Holant.Oracle
