import Holant.UniformField

/-! An arithmetic interface suffices to emit the literal dense field word.
Both table dimensions use the given index, so the name of every result
agrees with the name used for input entries. -/

set_option autoImplicit false
namespace Holant.Oracle.Modular.UniformResidue
open Encoding

private theorem write_operation {X : Type} {K : X → Type} (e : Index K)
    {enc : X → Word} (clock : Counts enc e.length) (f : ∀ x, K x → K x → K x)
    (run : ∀ {Y : Type} {code : Y → Word} (a : Y → X) {v w : ∀ y, K (a y)},
      Computes code (fun y => enc (a y)) →
      (e.pull a).Val code v → (e.pull a).Val code w →
      (e.pull a).Val code (fun y => f (a y) (v y) (w y))) :
    Computes enc (fun x => e.table x fun i => e.table x fun j =>
      unary (e.slot x (f x i j)).val) := by
  let cell := fun x i j => unary (e.slot x (f x i j)).val
  let d := e.pull (Y := Sigma K) Sigma.fst
  have outer : Computes (e.inspect enc) (fun s => enc s.1) := e.origin
  have inner : Computes (d.inspect (e.inspect enc)) (fun s => e.inspect enc s.1) := d.origin
  have row : d.Val (e.inspect enc) (fun s => s.2) := e.element
  apply e.tabulate (f := fun x i => e.table x (cell x i)) clock
  apply d.tabulate (f := fun s => cell s.1 s.2) (clock.read Sigma.fst outer)
  exact run (fun s : (i : Sigma K) × K i.1 => s.1.1) (outer.read Sigma.fst inner) (row.read Sigma.fst inner) d.element

theorem fieldWrite {X : Type} {K : X → Type} [∀ x, Field (K x)] (e : Index K)
    {enc : X → Word} (ops : e.Algebra enc) : Computes enc (fieldWord e) := by
  have add := write_operation e ops.clock (fun _ => (· + ·)) ops.plus
  have mul := write_operation e ops.clock (fun _ => (· * ·)) ops.times
  exact ops.clock.field (ops.zero.ordinal.field (ops.one.ordinal.field (add.field mul)))

end Holant.Oracle.Modular.UniformResidue
