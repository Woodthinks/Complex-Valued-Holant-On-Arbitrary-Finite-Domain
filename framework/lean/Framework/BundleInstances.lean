import Framework.VariableFamily
import Framework.ParallelObservation
import Framework.Transfer
import Framework.Bending

/-! Expanding every vertex gadget leaves a single ordinary diagram on the edge ends. Each open end has its own bundle of wires. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Observed Matrix Spaces

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

def labels (i : I) (z : Fin (r i) → B → D) : ℂ :=
  (H i).eval (fun p => z p.1 p.2)

def ports : (Σ v, Fin (r (G.label v)) × B) ≃ E × (B × Bool) :=
  (Equiv.sigmaProdDistrib (fun v => Fin (r (G.label v))) B).symm.trans
    ((Equiv.prodCongr (Bond.ports G) (Equiv.refl B)).trans
      ((Equiv.prodAssoc E Bool B).trans (Equiv.prodCongr (Equiv.refl E) (Equiv.prodComm Bool B))))

def diagram : Diagram F (E × (B × Bool)) :=
  Glue.rename (Substitution.gather (fun v => H (G.label v))) (ports G)

def unpack : (E × (B × Bool) → D) ≃ (E × Bool → B → D) where
  toFun z p b := z (p.1,b,p.2)
  invFun y p := y (p.1,p.2.2) p.2.1
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem opened (x : E × (B × Bool) → D) :
    (diagram G H).eval x=Bond.weight G (labels H) (unpack x) := by
  rw [diagram,Glue.eval_rename,Substitution.gather_eval]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq D] [Fintype D]
    [DecidableEq V] in
theorem cost : (diagram G H).vertices=∑ v, (H (G.label v)).vertices :=
  (Substitution.gather_size (fun v => H (G.label v))).1

end Holant.Framework.BundledEdges
