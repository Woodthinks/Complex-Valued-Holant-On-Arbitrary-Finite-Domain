import Holant.MachineFiniteSum
import Holant.MachineWiringSetup
import Holant.MachineRendered

/-!
# The input data of the Pauli contraction

At a physical assignment the solver reads the wiring, the ket entries,
the two one-wire coordinate changes and a nonzero reference per site.
The remaining structural hypotheses belong to the soundness proof.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Oracle Matrix
open Holant.Quadratic.Mixed
attribute [local instance] portFinite portDecidable portGroup

variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Index K}
  {R : ∀ x, Register (K x)} {d b w : ℕ}

abbrev Enumeration {k : Type} [Field k] (R : Register k) :=
  ∀ i, R.D i ≃ Fin (Fintype.card (R.D i))

abbrev Lettering {k : Type} [Field k] (R : Register k) :=
  ∀ i, R.G i ≃ Fin (Fintype.card (R.G i))

abbrev hereD {k : Type} [Field k] {R : Register k} (a : R.Enumeration) (i : Fin R.v)
    (j : Fin (R.r i)) : Port R.p R.D i j ≃ Fin (Fintype.card (Port R.p R.D i j)) :=
  a (R.p ⟨i,j⟩).1

abbrev hereG {k : Type} [Field k] {R : Register k} (a : R.Lettering) (i : Fin R.v)
    (j : Fin (R.r i)) : Port R.p R.G i j ≃ Fin (Fintype.card (Port R.p R.G i j)) :=
  a (R.p ⟨i,j⟩).1

structure Program (enc : X → Word) (e : Index K)
    (R : ∀ x, Register (K x)) (a : ∀ x, (R x).Enumeration) (c : ∀ x, (R x).Lettering)
    (d w : ℕ) : Prop where
  narrow : ∀ x i, Fintype.card ((R x).D i) ≤ d
  short : ∀ x i, (R x).r i ≤ w
  wires : Counts enc (fun x => (R x).n)
  gates : Counts enc (fun x => (R x).v)
  alphabet : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => Fintype.card ((R (t y)).D (i y))) ∧
    Counts code (fun y => Fintype.card ((R (t y)).G (i y)))
  arity : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (R (t y)).r (i y))
  endAt : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (j : ∀ y, Fin ((R (t y)).r (i y))),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (j y).val) →
    Counts code (fun y => ((R (t y)).p ⟨i y,j y⟩).1.val) ∧
    Known false (fun _ => True) code (fun y => ((R (t y)).p ⟨i y,j y⟩).2)
  scalar : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).scale (i y))
  ket : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (u : ∀ y, Mixed.State (R (t y)).p (R (t y)).D (i y)),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Positions code (fun y => hereD (R := R (t y)) (a (t y)) (i y)) u →
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).f (i y) (u y))
  chart : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).n)
    (u : ∀ y, (R (t y)).D (i y)) (z : ∀ y, (R (t y)).G (i y)),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (a (t y) (i y) (u y)).val) →
    Counts code (fun y => (c (t y) (i y) (z y)).val) →
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).U (i y) (u y) (z y)) ∧
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).V (i y) (z y) (u y))

end Holant.Quadratic.Mixed.WeylNetwork.Register
