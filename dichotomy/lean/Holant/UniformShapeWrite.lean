import Holant.UniformShapeMap
import Holant.MachinePorts
import Holant.MachineCollect

/-! Relabelling by arity changes only the header. The original counts
and ordered incidence records can be copied together. -/

set_option autoImplicit false

namespace Holant.Oracle.Modular.UniformResidue
open Encoding

private theorem header_fields {k n : ℕ} (f : Fin n → Option (Fin k)) (w : Word) :
    header (List.ofFn f) w =
      (List.ofFn fun i => true :: push (label (f i)) []).flatten ++ (false :: w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, header, List.flatten_cons, List.cons_append, List.append_assoc]
    rw [ih, ← push_append, List.nil_append]

theorem shapeWrite {D : Type} {F : Alphabet D} {X : Type} (G : X → Instance F) {k : ℕ}
    (b : ∀ i : F.Label, F.degree i ≤ k) {enc : X → Word}
    (h : Computes enc (fun x => input (G x))) :
    Computes enc (fun x => input (reshape (G x) (fun _ => b _))) := by
  let n := fun x => (G x).vertices
  let g := fun x => reshape (G x) (fun _ => b _)
  have degree := Header.ports (G := fun z : Range n => G z.1) (v := fun z => z.2)
    (h.atBase n) (Unary.index enc n)
  have l : Computes (atIndex enc n) (fun z => label ((g z.1).graph.label z.2)) :=
    (Builds.const _ [true]).append degree
  have records := Builds.collect (n := n)
    (fun x v => true :: push (label ((g x).graph.label v)) []) (Header.vertices h)
    ((Builds.const _ [true]).append (l.field (.const _ [])))
  refine (records.append ((Builds.const _ [false]).append (Header.body h))).congr fun x => ?_
  exact (header_fields (g x).graph.label _).symm

end Holant.Oracle.Modular.UniformResidue
