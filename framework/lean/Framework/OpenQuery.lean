import Framework.OpenTrace

/-! A single occurrence of an ordinary matrix at the selected edge. All remaining wires are explicit equalities, so the number of added vertices is linear in the number of edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.OpenEdge
open Matrix Bond Structure

variable {D V E : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable [Fintype V] [Fintype E] [DecidableEq E] (G : Wiring F.arity V E Empty)

def connect (A H : Diagram F Bool) : Diagram F Empty :=
  Glue.rename (Glue.join (Glue.rename A (Equiv.sumEmpty _ Empty).symm)
    (Glue.rename H (Equiv.sumEmpty _ Empty).symm)) (Equiv.sumEmpty Empty Empty)

theorem connected_query (A H : Diagram F Bool) :
    (connect A H).eval Empty.elim=trace (bend H*(bend A)ᵀ) := by
  rw [trace_pair,connect,Glue.eval_rename,Glue.eval_join]
  apply Finset.sum_congr rfl
  intro z _
  rw [Glue.eval_rename,Glue.eval_rename,show Systems.toTable (bend H)=H.eval from
    Systems.table_eq H.eval]
  rfl

def query (e : E) (W H : Diagram F Bool) := connect (free G e W) H

theorem one_edge (e : E) {W : Diagram F Bool} (w : W.eval=Systems.toTable 1)
    (H : Diagram F Bool) : (query G e W H).eval Empty.elim=
      trace (bend H*cut (weight G F.entry) (fun _ => 1) e) := by
  rw [query,connected_query,realize G e W w]

omit [Fintype D] [DecidableEq D] in
theorem size (e : E) (W H : Diagram F Bool) :
    (query G e W H).vertices=Fintype.card V + Fintype.card (Rest e)*W.vertices+H.vertices := by
  unfold query connect
  change (Glue.join _ _).vertices=_
  rw [Glue.vertices]
  change (free G e W).vertices+H.vertices=_
  unfold free Glue.install
  change (Glue.join _ _).vertices+H.vertices=_
  rw [Glue.vertices]
  change (inputDiagram F G.label (ports G)).vertices+
    (Glue.gather (fun _ : Rest e => W)).vertices+H.vertices=_
  rw [(Glue.gather_size _).1]
  simp [inputDiagram,Diagram.ofWiring]

end Holant.Framework.OpenEdge
