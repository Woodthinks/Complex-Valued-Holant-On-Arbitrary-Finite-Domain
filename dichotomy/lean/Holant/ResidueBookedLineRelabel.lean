import Holant.ResidueBookedGuardedLines
import Holant.ResidueTerminalLineAlphabet

/-! Identify a selected numerical terminal packet with the physical line
catalogue produced by the same normal book. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Cook.Directed Pauli Pauli.Sites.Selection Many.Restart
  Channel.Filtration.Data
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Channel.Filtration.Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)
  {X : Type} {S : X → Channel.Filtration.Data D} {K : X → Type} [∀ x,Field (K x)] {d a l r : ℕ}
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (bound : d ≤ r) (q : TerminalAlphabet.Queries P bound) (place : (S q.1).C × Fin a)
  (small : lineCount q.1 place.1 place.2 (TerminalAlphabet.chosen P bound q place.1) ≤ l)

include book in
theorem terminal_head_packet_relabel (t : n.scan.Selection.MarkedHead)
    (labels : n.scan.Selection.LabelsAt t.1.1) (selected : labels t.1.2 = t.2.val.1)
    (same : ((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).n =
      lineCount q.1 place.1 place.2 (TerminalAlphabet.chosen P bound q place.1)) :
    ∃ (h : History n.restart.pool) (origin : h.J → (n.scan.Selection.item t.1).J)
      (model : h.J → Option (Channel.Blocks (D × D) (D × D))),
      let line := fun j => History.branchLine (model j)
      let tag := Display.guardedLineTag line origin
      Display.Code n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1))
        (Conditional.named (Display.flattenedLine line)) ∧
      Display.Reads n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1))
        (Conditional.named (Display.flattenedLine line)) (n.restart.sites.position t.1)
        (n.scan.Selection.item t.1).E tag ∧
      ∃ e : {z : Fin (TerminalLineAlphabet.keys (l := l) P lineCount q.1 place).length //
          ∃ j : Fin l,TerminalLineAlphabet.selectFor (l := l) P lineCount q.1 place
            (TerminalAlphabet.chosen P bound q place.1) True z = some (some j)} ≃
          {name : Conditional.Name (Display.flattenedLine line) // tag name = t.2.val.1},
        ∀ i : Fin ((Pauli.Sites.Selection.packets n.placement.charts) t.1 t.2.val.1 t.2.val.2 t.2.property).n,
          n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) t i =
            Conditional.named (Display.flattenedLine line)
              (e (TerminalLineAlphabet.packetCodes P lineCount bound q place small (finCongr same i))).val := by
  obtain ⟨h,origin,model,_,_,code,read,names,eq⟩ := book.terminal_head_catalogue t labels selected
  let e := TerminalLineAlphabet.packetRelabelBySize P lineCount bound q place small same names
  refine ⟨h,origin,model,code,read,e,?_⟩
  intro i
  dsimp only [e]
  rw [TerminalLineAlphabet.packetRelabelBySize_code]
  exact eq i

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
