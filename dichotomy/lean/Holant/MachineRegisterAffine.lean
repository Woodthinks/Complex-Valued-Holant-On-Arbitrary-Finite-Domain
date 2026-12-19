import Holant.MachineRegisterPorts
import Holant.MachineRegisterKet
import Holant.MachineLine

/-!
# Local translations and phases of a queried label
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

include h N in
theorem views (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    ShapeRead code w d (n := fun y => (R (t y)).r (i y))
      (fun y j => Fintype.card (Port (R (t y)).p (R (t y)).G (i y) j)) where
  arity := h.arity t i ht hi
  short _ := h.short _ _
  bound _ _ := (N _).hd _
  value := by
    intro Z src q j hq hj
    have g := h.endAt (t ∘ q) (fun s => i (q s)) j (ht.read _ hq) (hi.read _ hq) hj
    exact (h.alphabet (t ∘ q) (fun z => ((R (t (q z))).p ⟨i (q z),j z⟩).1) (ht.read q hq) g.1).2

variable (read : Letters enc e R c z)
  (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
  (v : ∀ y, Mixed.State (R (t y)).p (R (t y)).G (i y))
  (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val))
  (hv : Positions code (fun y => hereG (R := R (t y)) (c (t y)) (i y)) v)

include h read ht hi hv in
theorem translate :
    Positions code (fun y => hereG (R := R (t y)) (c (t y)) (i y))
      (fun y => v y + shift (R (t y)).p (z (t y)) (i y)) := by
  intro Z src q j hq hj
  let k := fun u => (R (t (q u))).p ⟨i (q u),j u⟩
  have g := h.endAt (t ∘ q) (fun s => i (q s)) j (ht.read _ hq) (hi.read _ hq) hj
  exact (read.view (t ∘ q) (fun u => (k u).1) (fun u => v (q u) (j u))
    (fun u => (k u).2) (ht.read _ hq) g.1 (hv q j hq hj) g.2).1

include h read ht hi hv in
theorem phase (ops : e.RingOps false (fun _ => True) enc) :
    (e.pull t).Item false (fun _ => True) code (fun y =>
      ((R (t y)).pairings (i y)).val (frequency (R (t y)).p (z (t y)) (i y)) (v y)) := by
  simp only [Register.pairings,localPair,Oracle.Chart.Weyl.joint]
  apply (ops.read t ht).product (h.arity t i ht hi)
  intro Z src q j hq hj
  let k := fun u => (R (t (q u))).p ⟨i (q u),j u⟩
  have g := h.endAt (t ∘ q) (fun s => i (q s)) j (ht.read _ hq) (hi.read _ hq) hj
  exact (read.view (t ∘ q) (fun u => (k u).1) (fun u => v (q u) (j u))
    (fun u => (k u).2) (ht.read _ hq) g.1 (hv q j hq hj) g.2).2

end Holant.Quadratic.Mixed.WeylNetwork.Register.Program
