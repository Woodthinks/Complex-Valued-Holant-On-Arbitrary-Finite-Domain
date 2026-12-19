import Holant.MachineFieldTransfer
import Holant.MachinePorts
import Holant.MachineRingFold

/-! Exact polynomial-time evaluation on a one-element state set with
arbitrary algebraic weights. Each residue computation reads the original
vertex labels and multiplies their entries in the supplied field. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Oracle Integral

namespace Oracle.Modular

variable {D : Type} [Fintype D] [DecidableEq D] [Unique D] {F : Alphabet D}

theorem one_state_uniform (T : Model F) : Uniform T (fun _ _ => True) := by
  intro X enc G p K _ _ _ _ _ ρ e read _ ops entries _ _
  let d := Index.ordinal (fun x => (G x).vertices)
  let label := fun y : (x : X) × Fin (G x).vertices => (G y.1).graph.label y.2
  let weight := fun i : F.Label => T.table i (fun _ => default)
  have hr := read.read Sigma.fst d.origin
  have hl : Tests (d.inspect enc) label := Header.labelAt hr d.element
  have hv : (e.pull Sigma.fst).Item false (fun _ => True) (d.inspect enc)
      (fun y => ρ y.1 (weight (label y))) :=
    hl.branch (fun i y => Encoding.unary (e.slot y.1 (ρ y.1 (weight i))).val)
      (fun i => (entries (weight i)).read Sigma.fst d.origin)
  refine (ops.prod (d := d) (f := fun x v => ρ x (weight ((G x).graph.label v)))
    (Header.vertices read) hv).cong fun x => ?_
  unfold network Wiring.eval
  rw [Fintype.sum_unique]
  unfold Wiring.term
  exact Finset.prod_congr rfl fun v _ => congrArg (ρ x ∘ T.table ((G x).graph.label v))
    (Subsingleton.elim _ _)

end Oracle.Modular

/-- Every one-element domain satisfies the dichotomy, including weights
of infinite multiplicative order and instances with nullary vertices. -/
theorem one_state_dichotomy {D : Type} [Fintype D] [DecidableEq D] [Unique D]
    (F : Alphabet D) : DichotomyFor F := by
  have he : Easy F := Modular.Uniform.easy (good := fun _ _ => True)
    (Modular.one_state_uniform (model F))
    ⟨.const 0, fun _ _ => ⟨∅, by simp, fun _ _ _ => trivial⟩⟩
  exact ⟨fun _ => he, fun h => (h (FiniteProduct.passes F)).elim⟩

end Holant
