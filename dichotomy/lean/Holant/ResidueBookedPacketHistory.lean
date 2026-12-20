import Holant.ScalarBookedData
import Holant.ClassicalFiniteRetained
import Holant.ClassicalTerminalPacketHistory

/-! The packets in the numerical terminal construction come from the
charts stored in the same normal model as the selected book. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Cook.Directed Pauli Pauli.Sites.Selection Many.Restart
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Channel.Filtration.Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

theorem common_packet_history (_book : NormalBook n) (anchor : History n.restart.pool)
    {Y : Type} [Fintype Y] {Q : Placement _ D Y} {R : Channel.Op Y} (ha : anchor.Has Q R) :
    ∃ h : History n.restart.pool,h.Has Q R ∧ ∀ t : n.scan.Selection.MarkedHead,
      h.Copies (n.restart.sites.position t.1)
        (fun j => Pauli.Slot.action (Pauli.Slot.chart ((n.scan.Selection.item t.1).L.V t.2.val.1) t.2.val.2)
          (((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)) :=
  n.scan.Selection.common_terminal_packet_history (Pauli.Sites.Selection.packets n.placement.charts) n.restart.valid anchor ha

theorem common_packet_catalogs (_book : NormalBook n) (anchor : History n.restart.pool)
    {Y : Type} [Fintype Y] {Q : Placement _ D Y} {R : Channel.Op Y} (ha : anchor.Has Q R) :
    ∃ h : History n.restart.pool,h.Has Q R ∧ ∀ t : n.scan.Selection.MarkedHead,
      ∃ Z : h.J → Channel.Op ((D × D) × (D × D)),
        Display.Code n.restart.pool
          ((Pauli.Physical.matrices (n.restart.sites.position t.1)).pair
            (Pauli.Physical.matrices (n.restart.sites.position t.1))) (Conditional.named Z) ∧
        (h.P.pair ((Pauli.Physical.matrices (n.restart.sites.position t.1)).pair
          (Pauli.Physical.matrices (n.restart.sites.position t.1)))).Allows n.restart.pool
            (Pauli.Reader.controlled h.E (Conditional.named Z) (Conditional.relation Z)) ∧
        ∃ name : Conditional.Name Z,Conditional.named Z name =
          n.scan.Selection.headPacketProjector (Pauli.Sites.Selection.packets n.placement.charts) t :=
  n.scan.Selection.common_terminal_packet_catalogs (Pauli.Sites.Selection.packets n.placement.charts) n.restart.valid anchor ha

include book in
theorem terminal_head_history (v : Fin G.vertices) (a : n.scan.Selection.LabelsAt v) :
    let anchor := n.scan.Selection.history n.restart.valid v a
    ∃ h : History n.restart.pool,h.Has anchor.P (anchor.E anchor.val) ∧
      ∀ t : n.scan.Selection.MarkedHead,
        h.Copies (n.restart.sites.position t.1)
          (fun j => Pauli.Slot.action (Pauli.Slot.chart ((n.scan.Selection.item t.1).L.V t.2.val.1) t.2.val.2)
            (((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)) := by
  let anchor := n.scan.Selection.history n.restart.valid v a
  exact book.common_packet_history anchor anchor.has

theorem terminal_head_history_tagged (_book : NormalBook n) (v : Fin G.vertices) (a : n.scan.Selection.LabelsAt v)
    (i : ports G v) :
    let anchor := n.scan.Selection.history n.restart.valid v a
    ∃ (h : History n.restart.pool) (origin : h.J → (n.scan.Selection.item ⟨v,i⟩).J),
      h.Has anchor.P (anchor.E anchor.val) ∧ origin h.val = a i ∧
      Display.Reads n.restart.pool h.P h.E (n.restart.sites.P v i) (n.scan.Selection.E v i) origin ∧
      ∀ t : n.scan.Selection.MarkedHead,
        h.Copies (n.restart.sites.position t.1)
          (fun j => Pauli.Slot.action (Pauli.Slot.chart ((n.scan.Selection.item t.1).L.V t.2.val.1) t.2.val.2)
            (((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)) := by
  let anchor := n.scan.Selection.history n.restart.valid v a
  exact n.scan.Selection.common_terminal_packet_history_read (Pauli.Sites.Selection.packets n.placement.charts)
    n.restart.valid anchor anchor.has (fun labels => labels i)
    (n.scan.Selection.history_reads_block n.restart.valid v a i)

include book in
theorem terminal_head_history_guard (t : n.scan.Selection.MarkedHead)
    (a : n.scan.Selection.LabelsAt t.1.1) (selected : a t.1.2 = t.2.val.1) :
    let anchor := n.scan.Selection.history n.restart.valid t.1.1 a
    ∃ (h : History n.restart.pool) (origin : h.J → (n.scan.Selection.item t.1).J),
      h.Has anchor.P (anchor.E anchor.val) ∧ origin h.val = t.2.val.1 ∧
      Display.Reads n.restart.pool h.P h.E (n.restart.sites.position t.1)
        (n.scan.Selection.item t.1).E origin ∧
      Display.Reads n.restart.pool h.P h.E (Pauli.Physical.matrices (n.restart.sites.position t.1))
        ((n.scan.Selection.item t.1).L.matrixSector t.2.val.2) origin ∧
      ∀ u : n.scan.Selection.MarkedHead,
        h.Copies (n.restart.sites.position u.1)
          (fun j => Pauli.Slot.action (Pauli.Slot.chart ((n.scan.Selection.item u.1).L.V u.2.val.1) u.2.val.2)
            (((Pauli.Sites.Selection.packets n.placement.charts) u.1 u.2.val.1 u.2.val.2 u.2.property).T.U j)) := by
  obtain ⟨h,origin,anchorRead,tag,blockRead,copies⟩ :=
    book.terminal_head_history_tagged t.1.1 a t.1.2
  refine ⟨h,origin,anchorRead,tag.trans selected,blockRead,?_,copies⟩
  exact n.scan.Selection.history_reads_matrixSector n.restart.valid h t.1 t.2.val.2 origin blockRead

include book in
theorem terminal_head_guarded_packet (t : n.scan.Selection.MarkedHead)
    (a : n.scan.Selection.LabelsAt t.1.1) (selected : a t.1.2 = t.2.val.1) :
    let anchor := n.scan.Selection.history n.restart.valid t.1.1 a
    ∃ (h : History n.restart.pool) (origin : h.J → (n.scan.Selection.item t.1).J)
      (gate : h.J → Channel.Op ((D × D) × (D × D))),
      h.Has anchor.P (anchor.E anchor.val) ∧ origin h.val = t.2.val.1 ∧
      Display.Reads n.restart.pool h.P h.E (Pauli.Physical.matrices (n.restart.sites.position t.1))
        ((n.scan.Selection.item t.1).L.matrixSector t.2.val.2) origin ∧
      (h.P.pair ((Pauli.Physical.matrices (n.restart.sites.position t.1)).pair
        (Pauli.Physical.matrices (n.restart.sites.position t.1)))).Allows n.restart.pool
          (Register.control h.E gate) ∧
      gate h.val = n.scan.Selection.headPacketProjector (Pauli.Sites.Selection.packets n.placement.charts) t ∧
      (∀ j,(gate j).PosSemidef) ∧
      (∀ j,((n.scan.Selection.item t.1).L.matrixSector t.2.val.2 (origin j) ⊗ₖ
        (n.scan.Selection.item t.1).L.matrixSector t.2.val.2 (origin j)) * gate j = gate j) ∧
      ∀ j,gate j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks (D × D) (D × D)),c ≠ 0 ∧ B.rho = c • gate j := by
  obtain ⟨h,origin,anchored,tag,blockRead,guard,copies⟩ := book.terminal_head_history_guard t a selected
  obtain ⟨gate,available,selectedGate,positive,guarded,models⟩ :=
    n.scan.Selection.headPacket_guarded_branches (Pauli.Sites.Selection.packets n.placement.charts) n.restart.valid
      h t origin tag guard (copies t)
  exact ⟨h,origin,gate,anchored,tag,guard,available,selectedGate,positive,guarded,models⟩

theorem packet_line_catalogue_equiv (_book : NormalBook n) (t : n.scan.Selection.MarkedHead)
    {J₀ K₀ : Type} [Fintype J₀] (Q : J₀ → Channel.Op (D × D)) (tag : J₀ → K₀) (sector : K₀)
    (catalogue : Conditional.Sectors Q)
    (supported : ∀ j,tag j = sector →
      (n.scan.Selection.item t.1).L.matrixSector t.2.val.2 t.2.val.1 * Q j = Q j)
    (included : ∀ i,∃ j,tag j = sector ∧
      n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) t i = Q j) :
    ∃ e : Fin ((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃
        {j // tag j = sector},
      ∀ i,n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) t i = Q (e i).val :=
  n.scan.Selection.headPacketLine_catalogue_equiv (Pauli.Sites.Selection.packets n.placement.charts) t Q tag sector
    catalogue supported included

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
