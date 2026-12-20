import Holant.ClassicalAllSectorCatalogue
import Holant.ClassicalTerminalPacketHistory

/-! All block labels and all packet witnesses are represented on one
physical history. Each block has a point on this history, and every actual
packet copy is available at every one of those points. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Classical Kronecker

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (F : W.Registering)

theorem all_sector_packet_points (H : Physical S) (v : V)
    (initial : W.LabelsAt v) (i : I v) :
    ∃ (h : History S) (origin : h.J → (W.item ⟨v,i⟩).J)
      (point : (W.item ⟨v,i⟩).J → h.J),
      (∀ k,origin (point k) = k) ∧
      Display.Reads S h.P h.E (N.P v i) (W.E v i) origin ∧
      ∀ (t : W.MarkedHead),
        ∃ gate : h.J → Op ((B t.1 × B t.1) × (B t.1 × B t.1)),
          (h.P.pair ((Physical.matrices (N.position t.1)).pair
            (Physical.matrices (N.position t.1)))).Allows S (Register.control h.E gate) ∧
          ∀ k,gate (point k) = Register.control
            (Channel.outer ∘ (fun j => Slot.action
              (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
              ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)))
            (Channel.outer ∘ (fun j => Slot.action
              (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
              ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j))) := by
  let first := W.history H v initial
  obtain ⟨packets,_,copies⟩ := W.common_terminal_packet_history F H first first.has
  let h := (W.history H v initial).join packets
  let point (k : (W.item ⟨v,i⟩).J) : h.J := (Function.update initial i k,packets.val)
  refine ⟨h,(fun j => j.1 i),point,?_,?_,?_⟩
  · intro k
    simp [point]
  · exact History.join_preserves_read H first packets (fun labels => labels i)
      (W.history_reads_block H v initial i)
  · intro t
    obtain ⟨gate,available,selected⟩ := copies t
    refine ⟨fun j => gate j.2,Display.keep_right H first.code available,?_⟩
    intro k
    exact selected

end Holant.Pauli.Sites.Selection
