import Holant.ResidueBookedPacketHistory
import Holant.ClassicalTerminalGuardedLines

/-! The terminal packet, its physical line catalogue, its block read and
its line numbering are all obtained from the same normal book. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Cook.Directed Pauli Pauli.Sites.Selection Many.Restart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Channel.Filtration.Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

include book in
theorem terminal_head_catalogue (t : n.scan.Selection.MarkedHead)
    (a : n.scan.Selection.LabelsAt t.1.1) (selected : a t.1.2 = t.2.val.1) :
    let anchor := n.scan.Selection.history n.restart.valid t.1.1 a
    ∃ (h : History n.restart.pool) (origin : h.J → (n.scan.Selection.item t.1).J)
      (model : h.J → Option (Channel.Blocks (D × D) (D × D))),
      let line := fun j => History.branchLine (model j)
      let tag := Display.guardedLineTag line origin
      h.Has anchor.P (anchor.E anchor.val) ∧ origin h.val = t.2.val.1 ∧
      Display.Code n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1))
        (Conditional.named (Display.flattenedLine line)) ∧
      Display.Reads n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1))
        (Conditional.named (Display.flattenedLine line)) (n.restart.sites.position t.1)
        (n.scan.Selection.item t.1).E tag ∧
      ∃ e : Fin ((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃
          {name : Conditional.Name (Display.flattenedLine line) // tag name = t.2.val.1},
        ∀ i,n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) t i =
          Conditional.named (Display.flattenedLine line) (e i).val := by
  obtain ⟨h,origin,anchored,tag,blockRead,guard,copies⟩ :=
    book.terminal_head_history_guard t a selected
  obtain ⟨model,code,read,e,eq⟩ :=
    n.scan.Selection.headPacket_guarded_catalogue (Pauli.Sites.Selection.packets n.placement.charts) n.restart.valid
      h t origin tag blockRead guard (copies t)
  exact ⟨h,origin,model,anchored,tag,code,read,e,eq⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
