import Holant.MachineSchema

/-! Reading and extending catalogs. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Catalogued
open Encoding Transitions ClassicalSum

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {d : ℕ}
variable {S : X → Schema} (h : Catalogued enc S d)
include h

theorem read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Catalogued code (fun y => S (r y)) d where
  narrow y := h.narrow (r y)
  indices := h.indices.read r hr
  values q i hq := h.values (r ∘ q) i (hr.read q hq)

theorem letters {i : ∀ x, (S x).I} (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => Tape.array ((S x).letter (i x))) (fun x => (S x).L.values (i x)) :=
  h.values id i (.identity _) hi

theorem ordered : Tape enc (fun x => Tape.array (S x).name)
    (fun x => (S x).L.indices.dedup) :=
  h.indices.dedup (fun x => (S x).unique)

theorem card : Counts enc (fun x => Fintype.card (S x).I) :=
  h.ordered.count.cong (fun x => (S x).L.count)

theorem place {i : ∀ x, (S x).I} (hi : Tape enc (fun x => (S x).name) i) :
    Counts enc (fun x => ((S x).L.order (i x)).val) :=
  h.ordered.position (f := fun x => (S x).L.order) (fun x => (S x).ordered)
    hi (fun x => (S x).unique)

theorem select {j : ∀ x, Fin (Fintype.card (S x).I)} (hj : Counts enc (fun x => (j x).val)) :
    Tape enc (fun x => (S x).name) (fun x => (S x).L.order.symm (j x)) :=
  h.ordered.getElem hj (fun x => (S x).L.count.symm ▸ (j x).isLt)

theorem keys : Tape enc (fun x => Tape.array (S x).key) (fun x => (S x).L.keys) := by
  unfold ClassicalSum.Learning.Catalog.keys
  apply h.indices.flatMap
  intro Y code r i hr hi
  have l := h.values r i hr hi
  apply l.flatMap
  intro Z base q u hq hu
  apply (l.read q hq).map
  intro W src t v ht hv
  exact (((hi.read q hq).read t ht).of_pair ((hu.read t ht).of_pair hv)).build

theorem entries : Catalogued enc (fun x => (S x).entries) d where
  narrow x p := h.narrow x p.1
  indices := by
    change Tape enc (fun x => Tape.array (S x).entry) (fun x => (S x).L.entries.indices)
    unfold ClassicalSum.Learning.Catalog.entries
    apply h.indices.flatMap
    intro Y code r i hr hi
    apply (h.values r i hr hi).map
    intro Z base q v hq hv
    exact (hi.read q hq).build.field hv.build
  values := by
    intro Y code r i hr hi
    exact h.values r (fun y => (i y).1) hr hi.build.fst

theorem copies {n : X → ℕ} (hn : Counts enc n) :
    Catalogued enc (fun x => (S x).copies (n x)) d where
  narrow x p := h.narrow x p.2
  indices := by
    change Tape enc (fun x => Tape.array (Tape.pair (Tape.number (n := n x)) (S x).name))
      (fun x => ((S x).L.copies (n x)).indices)
    unfold ClassicalSum.Learning.Catalog.copies
    apply (Tape.range hn).flatMap
    intro Y code r k hr hk
    apply (h.indices.read r hr).map
    intro Z base q v hq hv
    exact (hk.read q hq).of_pair hv
  values := by
    intro Y code r i hr hi
    exact h.values r (fun y => (i y).2) hr hi.build.snd

end Holant.Oracle.Catalogued
