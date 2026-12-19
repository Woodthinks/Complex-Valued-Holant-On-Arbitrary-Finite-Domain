import Holant.MachineCatalog

/-! Assignment tables, partial assignments and unary transition tables. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Catalogued
open Encoding Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {d : ℕ} {S : X → Schema}
variable {A : ∀ x, (S x).I → Type} {a : ∀ x i, A x i → Word}
variable {i : ∀ x, (S x).I} (h : Catalogued enc S d)
include h

theorem tuple {v : ∀ x i, A x i}
    (hv : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, (S (r y)).I),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) j →
      Tape code (fun y => a (r y) (j y)) (fun y => v (r y) (j y))) :
    Tape enc (fun x => (S x).tuple (a x)) v := by
  let n := fun x => Fintype.card (S x).I
  have t := Builds.base (ε := false) (ok := fun _ => True) enc n
  have j := (h.read Sigma.fst t).select (j := fun y => y.2) (Unary.index _ _)
  exact Builds.collect_vector (fun x k => a x ((S x).L.order.symm k) (v x ((S x).L.order.symm k)))
    h.card (hv Sigma.fst _ t j)

theorem access {v : ∀ x i, A x i} (hv : Tape enc (fun x => (S x).tuple (a x)) v)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => a x (i x)) (fun x => v x (i x)) := by
  apply (hv.build.atPosition
    (fun x k => a x ((S x).L.order.symm k) (v x ((S x).L.order.symm k)))
    (fun x => (S x).L.order (i x)) (h.place hi)).congr
  intro x
  rw [Equiv.symm_apply_apply]

theorem row {v : ∀ x, Row (S x).D}
    (hv : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, (S (r y)).I),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) j →
      Tape code (fun y => (S (r y)).letter (j y)) (fun y => v (r y) (j y))) :
    Tape enc (fun x => (S x).row) v :=
  h.tuple (A := fun x => (S x).D) (a := fun x => (S x).letter) hv

theorem cell {v : ∀ x, Row (S x).D} (hv : Tape enc (fun x => (S x).row) v)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => (S x).letter (i x)) (fun x => v x (i x)) :=
  h.access (A := fun x => (S x).D) (a := fun x => (S x).letter) hv hi

theorem pins {v : ∀ x, Pins (S x).D}
    (hv : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, (S (r y)).I),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) j →
      Tape code (fun y => Tape.opt ((S (r y)).letter (j y))) (fun y => v (r y) (j y))) :
    Tape enc (fun x => (S x).pins) v :=
  h.tuple (A := fun x j => Option ((S x).D j))
    (a := fun x j => Tape.opt ((S x).letter j)) hv

theorem pin {v : ∀ x, Pins (S x).D} (hv : Tape enc (fun x => (S x).pins) v)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => Tape.opt ((S x).letter (i x))) (fun x => v x (i x)) :=
  h.access (A := fun x j => Option ((S x).D j))
    (a := fun x j => Tape.opt ((S x).letter j)) hv hi

theorem all {p : ∀ x, (S x).I → Prop}
    (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, (S (r y)).I),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) j →
      Tests code (fun y => p (r y) (j y))) :
    Tests enc (fun x => ∀ j, p x j) := by
  apply (h.indices.forall_mem hp).iff
  intro x
  exact ⟨fun t i => t i ((S x).L.complete i),fun t i _ => t i⟩

theorem allLetters (hi : Tape enc (fun x => (S x).name) i)
    {p : ∀ x, (S x).D (i x) → Prop}
    (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).D (i (r y))),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).letter (i (r y))) v →
      Tests code (fun y => p (r y) (v y))) :
    Tests enc (fun x => ∀ v, p x v) := by
  apply ((h.letters hi).forall_mem hp).iff
  intro x
  exact ⟨fun t v => t v ((S x).L.full _ v),fun t v _ => t v⟩

end Holant.Oracle.Catalogued
