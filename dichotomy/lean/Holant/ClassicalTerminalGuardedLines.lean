import Holant.ClassicalTerminalPacketHistory
import Holant.ClassicalPacketSelectedRecovery
import Holant.ClassicalReadsQuotient

/-! Compile the actual book packet into one guarded, history-controlled
line system, retaining the exact packet on the selected branch. -/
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

theorem headPacket_guarded_line_system (H : Physical S) (h : History S) (t : W.MarkedHead)
    (origin : h.J → (W.item t.1).J) (selected : origin h.val = t.2.val.1)
    (guardRead : Display.Reads S h.P h.E (Physical.matrices (N.position t.1))
      ((W.item t.1).L.matrixSector t.2.val.2) origin)
    (copies : h.Copies (N.position t.1)
      (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
        ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j))) :
    ∃ model : h.J → Option (Channel.Blocks (B t.1 × B t.1) (B t.1 × B t.1)),
      (h.P.pair ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))).Allows S
        (Register.control h.E (fun j => Register.control (History.branchLine (model j)) (History.branchLine (model j)))) ∧
      (∀ j,Conditional.Sectors (History.branchLine (model j))) ∧
      Register.control (History.branchLine (model h.val)) (History.branchLine (model h.val)) =
        W.headPacketProjector F t ∧
      ∀ j i,(W.item t.1).L.matrixSector t.2.val.2 (origin j) * History.branchLine (model j) i =
        History.branchLine (model j) i := by
  obtain ⟨gate,available,atSelected,positive,guarded,models⟩ :=
    W.headPacket_guarded_branches F H h t origin selected guardRead copies
  let C := fun j => (W.item t.1).L.matrixSector t.2.val.2 (origin j)
  have sector := (W.item t.1).L.matrix_sectors t.2.val.2 (W.item t.1).panel.sectors
  obtain ⟨model,copy,lines,rho,supported⟩ := History.copy_of_guarded_matched_branches H h gate C
    (fun j => sector.adj (origin j)) (fun j => sector.idem (origin j)) positive available guarded models
  have positiveCount : 0 < (F t.1 t.2.val.1 t.2.val.2 t.2.property).n := by
    rw [(F t.1 t.2.val.1 t.2.val.2 t.2.property).size]
    positivity
  let _ : Nonempty (Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n) := ⟨⟨0,positiveCount⟩⟩
  have actual := Slot.Hilbert.packetLine_sectors
    (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
    (F t.1 t.2.val.1 t.2.val.2 t.2.property).T
    (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2)
  have traces (i : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n) :
      trace (W.headPacketLine F t i) = 1 :=
    Slot.Hilbert.packetLine_trace _ _ (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2) i
  have selectedRho : History.branchRho (model h.val) =
      (trace (Conditional.copyTable (E := W.headPacketLine F t)))⁻¹ •
        Conditional.copyTable (E := W.headPacketLine F t) := by
    rw [rho h.val,atSelected,W.headPacketProjector_eq_copy F t]
    rfl
  have selectedCopy := History.branchLine_selected_copy actual traces (model h.val) selectedRho
  refine ⟨model,copy,lines,?_,supported⟩
  rw [W.headPacketProjector_eq_copy F t]
  exact selectedCopy

/-- Forget the history tag while preserving the physical block read. -/
theorem headPacket_merged_reads (H : Physical S) (h : History S) (t : W.MarkedHead)
    (origin : h.J → (W.item t.1).J)
    (blockRead : Display.Reads S h.P h.E (N.position t.1) (W.item t.1).E origin)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (lineCopy : (h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
      (Register.control h.E (fun j => Register.control (line j) (line j))))
    (guarded : ∀ j i,(W.item t.1).L.matrixSector t.2.val.2 (origin j) * line j i = line j i) :
    Display.Code S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line)) ∧
    Display.Reads S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line))
      (N.position t.1) (W.item t.1).E (Display.guardedLineTag line origin) := by
  let tagged := Display.taggedLine_code line H h.code lineSectors lineCopy
  let merged := Display.mergedLine_code line H h.code lineSectors lineCopy
  let block : Display.Code S (N.position t.1) (W.item t.1).E :=
    ⟨(W.item t.1).panel.sectors,(W.item t.1).panel.gate⟩
  have readBlock := Display.taggedLine_reads_block_general line H h.code lineSectors lineCopy origin blockRead
  have sector := (W.item t.1).L.matrix_sectors t.2.val.2 (W.item t.1).panel.sectors
  refine ⟨merged.1,?_⟩
  exact Display.Reads.factor_surjective H tagged merged.1 block
    (Display.flattenedLineName line lineSectors) (origin ∘ Sigma.fst)
    (Display.guardedLineTag line origin) merged.2 readBlock
    (Display.flattenedLineName_surjective line lineSectors)
    (fun p => (Display.guardedLineTag_aligned line lineSectors sector origin guarded p).symm)

/-- Produce the actual physical line catalogue, block read, and numerical
packet bijection from the same selected history and sector. -/
theorem headPacket_guarded_catalogue (H : Physical S) (h : History S) (t : W.MarkedHead)
    (origin : h.J → (W.item t.1).J) (selected : origin h.val = t.2.val.1)
    (blockRead : Display.Reads S h.P h.E (N.position t.1) (W.item t.1).E origin)
    (guardRead : Display.Reads S h.P h.E (Physical.matrices (N.position t.1))
      ((W.item t.1).L.matrixSector t.2.val.2) origin)
    (copies : h.Copies (N.position t.1)
      (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
        ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j))) :
    ∃ model : h.J → Option (Channel.Blocks (B t.1 × B t.1) (B t.1 × B t.1)),
      let line := fun j => History.branchLine (model j)
      let tag := Display.guardedLineTag line origin
      Display.Code S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line)) ∧
      Display.Reads S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line))
        (N.position t.1) (W.item t.1).E tag ∧
      ∃ e : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃
          {name : Conditional.Name (Display.flattenedLine line) // tag name = t.2.val.1},
        ∀ i,W.headPacketLine F t i = Conditional.named (Display.flattenedLine line) (e i).val := by
  obtain ⟨model,copy,lines,selectedCopy,guarded⟩ :=
    W.headPacket_guarded_line_system F H h t origin selected guardRead copies
  let line := fun j => History.branchLine (model j)
  let tag := Display.guardedLineTag line origin
  have sector := (W.item t.1).L.matrix_sectors t.2.val.2 (W.item t.1).panel.sectors
  have code := W.headPacket_merged_reads H h t origin blockRead line lines copy guarded
  have support : ∀ name,tag name = t.2.val.1 →
      (W.item t.1).L.matrixSector t.2.val.2 t.2.val.1 *
        Conditional.named (Display.flattenedLine line) name = Conditional.named (Display.flattenedLine line) name := by
    intro name eq
    rw [← eq]
    exact Display.guardedLineTag_supported line lines sector origin guarded name
  have tagged : ∀ j : Fin (History.branchCount (model h.val)),
      tag (Display.flattenedLineName line lines ⟨h.val,j⟩) = t.2.val.1 := by
    intro j
    exact (Display.guardedLineTag_aligned line lines sector origin guarded ⟨h.val,j⟩).trans selected
  obtain ⟨e,he⟩ := W.headPacketLine_merged_equiv F H h t line lines copy tag t.2.val.1 support
    (W.headPacketLine_covered_of_copy F h t line lines selectedCopy) tagged
  exact ⟨model,code.1,code.2,e,he⟩

end Holant.Pauli.Sites.Selection
