import Compatibility.LinearProgramming.Solver
import Holant.ListedResult

/-! A polynomial-time algorithm for closed representatives over finite fields. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Compatibility
open Channel.Filtration Oracle
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem rigidity {X : Type} {enc : X → Word} {S : X → Data D}
    (h : Data.InputData enc S) : Tests enc (fun x => Program.Rigid (S x).P) :=
  h.rigid solver

omit [Nonempty D] in
theorem terminate (d : Data D) (h : Physical.Graded d.pin d.label d.table) :
    ∃ q u n, Physical.Path d.pin d.label d.table q u n ∧
      n ≤ Fintype.card d.C * Fintype.card D ^ 2 * (Fintype.card (Physical.Cells D d.I) + 1) +
        Fintype.card (Physical.Cells D d.I) ∧ Physical.Graded d.pin q u ∧ Physical.Terminal d.pin q u :=
  Physical.finish d.pin d.label solver d.table h

theorem compress {X : Type} {enc : X → Word} {S : X → Data D}
    [∀ x, DecidableEq (S x).C] (h : Data.InputData enc S)
    (g : ∀ x, Physical.Graded (S x).pin (S x).label (S x).table) :
    ∃ z : ∀ x, (S x).State,
      Data.InputData enc (fun x => (S x).loadState (z x)) ∧
      ∀ x, Packed.Below (Physical.pack (S x).pin (S x).table) (Physical.pack (S x).pin (z x).2) ∧
        Packed.Closed (Physical.pack (S x).pin (z x).2) :=
  h.reduce solver g

end Holant.Compatibility

#print axioms Holant.Compatibility.rigidity
#print axioms Holant.Compatibility.terminate

#print axioms Holant.Compatibility.compress
