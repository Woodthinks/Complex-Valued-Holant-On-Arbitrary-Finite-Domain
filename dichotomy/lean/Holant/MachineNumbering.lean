import Holant.MachineWeights
import Holant.QuadraticFrame

/-!
# Computational presentations of the wire alphabets of registered frames

Any numbering suffices, and different wires may have different groups.
The compiler picks the first element in each numbering as a default.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions Quadratic.Mixed

variable {L K : Type} [Field K] {d b : ℕ} (F : Quadratic.Mixed.Frame L K d b)
abbrev Numbering := ∀ i, F.D i ≃ Fin (Fintype.card (F.D i))

theorem Tape.number_unique {n : ℕ} : Function.Injective (number (n := n)) := by
  intro x y h
  have t := congrArg List.length h
  simp only [number,unary,List.length_replicate] at t
  exact Fin.ext t

namespace Numbering
variable {F} (s : Numbering F)
def schema : Schema where
  I := Fin F.n
  D := F.D
  finite := inferInstance
  finiteD := F.df
  eq := inferInstance
  eqD := F.de
  L := {
    indices := List.finRange F.n
    values := fun i => (List.finRange _).map (s i).symm
    complete := by simp
    full := by
      intro i v
      exact List.mem_map.mpr ⟨s i v,by simp,Equiv.symm_apply_apply _ _⟩ }
  name := Tape.number
  letter i v := Tape.number (s i v)
  unique := Tape.number_unique
  distinct i := Tape.number_unique.comp (s i).injective

def start : Row F.D :=
  fun i => (s i).symm ⟨0,Fintype.card_pos⟩

theorem narrow : s.schema.width d := by
  intro i
  constructor
  · simpa [schema] using F.hd i
  · intro v
    simp only [schema,Tape.number,unary,List.length_replicate]
    exact (s i v).isLt.le.trans (F.hd i)

end Numbering

section Program
variable {X : Type} {enc : X → Word} {L K : X → Type} [∀ x, Field (K x)]
variable {F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b} {s : ∀ x, Numbering (F x)}

structure Numbered (enc : X → Word) {L K : X → Type} [∀ x, Field (K x)]
    {F : ∀ x, Quadratic.Mixed.Frame (L x) (K x) d b} (s : ∀ x, Numbering (F x)) : Prop where
  wires : Counts enc (fun x => (F x).n)
  size : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (F (r y)).n),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => Fintype.card ((F (r y)).D (i y)))

namespace Numbered
variable (h : Numbered enc s)
include h

theorem catalog : Catalogued enc (fun x => (s x).schema) d where
  narrow x := (s x).narrow
  indices := Tape.range h.wires
  values := by
    intro Y code r i hr hi
    change Tape code (fun y => Tape.array ((s (r y)).schema.letter (i y)))
      (fun y => (List.finRange _).map (s (r y) (i y)).symm)
    apply (Tape.range (h.size r i hr hi)).map
    intro Z src q v _ hv
    apply hv.build.congr
    intro z
    simp [Numbering.schema]

theorem start :
    Tape enc (fun x => (s x).schema.row) (fun x => (s x).start) := by
  apply h.catalog.row
  intro Y code r i _ _
  apply (Builds.const _ []).congr
  intro y
  simp [Numbering.schema,Numbering.start,Tape.number,unary]

end Numbered
end Program
end Holant.Oracle
