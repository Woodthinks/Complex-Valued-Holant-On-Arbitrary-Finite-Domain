import Holant.MachineRegisterAffine

/-!
# Computing all label entries using only local ket tables
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register.Program
open Oracle
attribute [local instance] portFinite portDecidable portGroup

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {L K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Register (K x)} {d w b : ℕ}
  {a : ∀ x, (R x).Enumeration} {c : ∀ x, (R x).Lettering}
  {z : ∀ x, Label (R x).G (R x).B}
  (h : Program enc e R a c d w) (N : ∀ x, (R x).Naming (L x) d b)
  (ops : e.RingOps false (fun _ => True) enc)

include h N ops in
theorem equations (read : Letters enc e R c z)
    (i : ∀ x, Fin (R x).v) (hi : Counts enc (fun x => (i x).val)) :
    Equations enc e
      (fun y x => ((R y).pairings (i y)).val (frequency (R y).p (z y) (i y)) x *
        (R y).ket (i y) x)
      (fun y x => (R y).ket (i y) (x + shift (R y).p (z y) (i y))) := by
  let u := fun y => hereG (R := R y) (c y) (i y)
  let j := ShapeRead.cells u
  have hc := h.views N id i (.identity _) hi
  have t := j.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have g := hc.cursor u
  refine ⟨j,hc.clock u,?_,?_⟩
  · exact (ops.read _ t).mul (h.phase read _ _ _ t (hi.read _ t) g ops)
      (h.transformed ops _ _ _ t (hi.read _ t) g)
  · exact h.transformed ops _ _ _ t (hi.read _ t) (h.translate read _ _ _ t (hi.read _ t) g)

include h ops in
theorem lines {l : ∀ x, L x} (s : Decode enc e R c N l) :
    LineData enc e (fun x => (R x).assemble (N x)) l where
  decoded := s.active
  test t z i ht hz hi :=
    (h.read t ht).equations (fun y => N (t y)) (ops.read _ ht) (s.use t z ht hz) i hi

end Holant.Quadratic.Mixed.WeylNetwork.Register.Program
