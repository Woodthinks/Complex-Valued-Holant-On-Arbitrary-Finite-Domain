import Holant.ScalarCoverPointRead
import Holant.ScalarCoverSlotReindex

/-! Scalar extension of a slot projector commutes with the two frame maps. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
variable {D : Type} [Fintype D]

theorem packet_pull_map {s t I : Type} [Field s] [Field t] [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i,Fintype (A i)] (φ : s →+* t) (i : I)
    (U : Matrix D (JointFrame.Word A) s) (V : Matrix (JointFrame.Word A) D s)
    (Q : Relay.Label D s) :
    ((slotReadback (A:=A) (K:=s) i * stack V U) * Q *
      (stack U V * slotEmbedding (A:=A) (K:=s) i)).map φ =
    (slotReadback (A:=A) (K:=t) i * stack (V.map φ) (U.map φ)) * Q.map φ *
      (stack (U.map φ) (V.map φ) * slotEmbedding (A:=A) (K:=t) i) := by
  simp only [Matrix.map_mul,stack_map,slot_embedding_map,slot_readback_map]


end Holant.Oracle.Modular.TerminalProjectors
