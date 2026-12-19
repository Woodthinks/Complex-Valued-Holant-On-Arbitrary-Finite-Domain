import Holant.MachineRegisterKet

/-!
# Compiling the value of a mixed register

Finite field operations and the original input programs suffice.
The physical dual is absent from the computation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register.Program
open Oracle
variable {X : Type} {enc : X → Word} {L K : X → Type} [∀ x, Field (K x)] {e : Index K}
  {R : ∀ x, Register (K x)} {d w b : ℕ}
  {a : ∀ x, (R x).Enumeration} {c : ∀ x, (R x).Lettering}
  (h : Program enc e R a c d w) (N : ∀ x, (R x).Naming (L x) d b)
  (ops : e.RingOps false (fun _ => True) enc)

include h N in
theorem numbered :
    Numbered (F := fun x => (R x).assemble (N x)) enc c where
  wires := h.wires
  size t i ht hi := (h.alphabet t i ht hi).2

include h N ops in
theorem rendered :
    Rendered (F := fun x => (R x).assemble (N x)) enc e c where
  toNumbered := h.numbered N
  gates := h.gates
  arity t i ht hi := h.arity t i ht hi
  input t i j ht hi hj := (h.endAt t i j ht hi hj).1
  ket := by
    intro Y code t i ht hi
    constructor
    intro Z src q v hq hv
    apply h.transformed ops (t ∘ q) (fun z => i (q z))
      (fun z => read (R (t (q z))).p (v z) (i (q z))) (ht.read q hq) (hi.read q hq)
    intro W name s j hs hj
    have he := (ht.read q hq).read s hs
    have g := h.endAt (t ∘ q ∘ s) (fun u => i (q (s u))) j he ((hi.read q hq).read s hs) hj
    have rows := (h.numbered N).catalog.read (t ∘ q ∘ s) he
    exact rows.cell (hv.read _ hs) g.1

include h ops in
theorem reference :
    e.Item false (fun _ => True) enc (fun x => (R x).reference) :=
  ops.product h.gates h.scalar

variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
  {p : X → ℕ} [∀ x, CharP (K x) (p x)]

include h ops N in
theorem value (hp : ∀ x, d < p x) :
    e.Item false (fun _ => True) enc (fun x => (R x).value) :=
  (ops.mul (h.reference ops) ((h.rendered N ops).compute ops hp)).cong
    (fun x => (R x).evaluated (N x))

end Holant.Quadratic.Mixed.WeylNetwork.Register.Program
