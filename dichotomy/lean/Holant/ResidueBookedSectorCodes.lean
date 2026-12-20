import Holant.ResidueBookedGuardedLines
import Holant.ClassicalTerminalIdentityLines
import Holant.ClassicalSectorTuple
import Holant.ClassicalSectorTuplePhysical

/-! Each sector of an actual terminal slot has a physical code. Marked
sectors use the packet from the normal book, while an unmarked sector
uses the physical block identity code. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Cook.Directed Pauli Pauli.Sites.Selection Many.Restart
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Channel.Filtration.Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

include book in
theorem terminal_slot_sector_codes (t : n.scan.Selection.MarkedHead)
    (initial : n.scan.Selection.LabelsAt t.1.1) :
    ∀ sector : (n.scan.Selection.item t.1).J,
      ∃ (L : Type) (_ : Fintype L) (line : L → Channel.Op (D × D))
        (tag : L → (n.scan.Selection.item t.1).J),
        Display.Code n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1)) line ∧
        Display.Reads n.restart.pool (Pauli.Physical.matrices (n.restart.sites.position t.1)) line
          (n.restart.sites.position t.1) (n.scan.Selection.item t.1).E tag ∧
        (∀ mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2,
          let head : n.scan.Selection.MarkedHead := ⟨t.1,⟨⟨sector,t.2.val.2⟩,mark⟩⟩
          ∃ e : Fin ((Pauli.Sites.Selection.packets n.placement.charts) head.1 head.2.val.1 head.2.val.2 head.2.property).n ≃
              {name : L // tag name = sector},
            ∀ j,n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) head j = line (e j).val) ∧
        (¬(n.scan.Selection.item t.1).Marked sector t.2.val.2 →
          ∃ name : L,tag name = sector ∧
            line name = Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E) sector) := by
  intro sector
  by_cases mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2
  · let head : n.scan.Selection.MarkedHead := ⟨t.1,⟨⟨sector,t.2.val.2⟩,mark⟩⟩
    let labels := Function.update initial t.1.2 sector
    have selected : labels head.1.2 = head.2.val.1 := by simp [labels,head]
    obtain ⟨h,origin,model,_,_,code,read,e,eq⟩ := book.terminal_head_catalogue head labels selected
    let line := fun j => History.branchLine (model j)
    refine ⟨Conditional.Name (Display.flattenedLine line),inferInstance,
      Conditional.named (Display.flattenedLine line),Display.guardedLineTag line origin,
      code,read,?_,?_⟩
    · intro mark'
      have same : mark' = mark := Subsingleton.elim _ _
      cases same
      exact ⟨e,eq⟩
    · intro absent
      exact (absent mark).elim
  · let block : Display.Code n.restart.pool (n.restart.sites.position t.1)
        (n.scan.Selection.item t.1).E :=
        ⟨(n.scan.Selection.item t.1).panel.sectors,(n.scan.Selection.item t.1).panel.gate⟩
    refine ⟨(n.scan.Selection.item t.1).J,inferInstance,
      Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E),id,
      block.matrixIdentity_code n.restart.valid,block.matrixIdentity_reads_physical n.restart.valid,?_,?_⟩
    · intro mark'
      exact (mark mark').elim
    · intro _
      exact ⟨sector,rfl,rfl⟩

/-- Pack the independently recovered sector codes into one family of
physical registers on the same terminal slot. -/
structure SectorCodes (t : n.scan.Selection.MarkedHead) where
  Name : (n.scan.Selection.item t.1).J → Type
  [finite : ∀ sector,Fintype (Name sector)]
  line : ∀ sector,Name sector → Channel.Op (D × D)
  tag : ∀ sector,Name sector → (n.scan.Selection.item t.1).J
  code : ∀ sector,Display.Code n.restart.pool
    (Pauli.Physical.matrices (n.restart.sites.position t.1)) (line sector)
  read : ∀ sector,Display.Reads n.restart.pool
    (Pauli.Physical.matrices (n.restart.sites.position t.1)) (line sector)
    (n.restart.sites.position t.1) (n.scan.Selection.item t.1).E (tag sector)
  packet : ∀ sector (mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2),
    let head : n.scan.Selection.MarkedHead := ⟨t.1,⟨⟨sector,t.2.val.2⟩,mark⟩⟩
    ∃ e : Fin ((Pauli.Sites.Selection.packets n.placement.charts) head.1 head.2.val.1 head.2.val.2 head.2.property).n ≃
        {name : Name sector // tag sector name = sector},
      ∀ j,n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) head j = line sector (e j).val
  identity : ∀ sector,¬(n.scan.Selection.item t.1).Marked sector t.2.val.2 →
    ∃ name : Name sector,tag sector name = sector ∧
      line sector name = Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E) sector

attribute [instance] SectorCodes.finite

include book in
theorem sectorCodes_nonempty (t : n.scan.Selection.MarkedHead)
    (initial : n.scan.Selection.LabelsAt t.1.1) : Nonempty (SectorCodes (n := n) t) := by
  choose name finite line tag properties using book.terminal_slot_sector_codes t initial
  exact ⟨{ Name := name
           finite := finite
           line := line
           tag := tag
           code := fun k => (properties k).1
           read := fun k => (properties k).2.1
           packet := fun k => (properties k).2.2.1
           identity := fun k => (properties k).2.2.2 }⟩

def SectorCodes.catalogue {t : n.scan.Selection.MarkedHead} (codes : SectorCodes (n := n) t) :
    Display.Catalog n.restart.pool codes.Name :=
  Display.SectorTuple.physicalCatalog (Pauli.Physical.matrices (n.restart.sites.position t.1))
    codes.line codes.code

theorem SectorCodes.tuple_code {t : n.scan.Selection.MarkedHead} (codes : SectorCodes (n := n) t) :
    Display.Code n.restart.pool (codes.catalogue.place id) (codes.catalogue.sectors id) :=
  codes.catalogue.joint n.restart.valid id

theorem SectorCodes.name_nonempty {t : n.scan.Selection.MarkedHead}
    (codes : SectorCodes (n := n) t) (sector : (n.scan.Selection.item t.1).J) :
    Nonempty (codes.Name sector) := by
  by_cases mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2
  · let head : n.scan.Selection.MarkedHead := ⟨t.1,⟨⟨sector,t.2.val.2⟩,mark⟩⟩
    obtain ⟨e,_⟩ := codes.packet sector mark
    exact ⟨(e 0).val⟩
  · obtain ⟨name,_,_⟩ := codes.identity sector mark
    exact ⟨name⟩

theorem SectorCodes.name_card_bound {t : n.scan.Selection.MarkedHead}
    (codes : SectorCodes (n := n) t) (sector : (n.scan.Selection.item t.1).J) :
    Fintype.card (codes.Name sector) ≤ Fintype.card D ^ 2 := by
  have bound := (codes.code sector).sectors.bound
  simpa [Fintype.card_prod,pow_two] using bound

theorem SectorCodes.name_card_positive {t : n.scan.Selection.MarkedHead}
    (codes : SectorCodes (n := n) t) (sector : (n.scan.Selection.item t.1).J) :
    0 < Fintype.card (codes.Name sector) := by
  let _ : Nonempty (codes.Name sector) := codes.name_nonempty sector
  exact Fintype.card_pos

theorem SectorCodes.tuple_tag_relation {t : n.scan.Selection.MarkedHead}
    (codes : SectorCodes (n := n) t) (sector : (n.scan.Selection.item t.1).J) :
    ((n.restart.sites.position t.1).pair (codes.catalogue.place id)).Allows n.restart.pool
      (Pauli.Reader.controlled (n.scan.Selection.item t.1).E (codes.catalogue.sectors id)
        (fun block row => if block = codes.tag sector (row sector) then 1 else 0)) := by
  let block : Display.Code n.restart.pool (n.restart.sites.position t.1)
      (n.scan.Selection.item t.1).E :=
    ⟨(n.scan.Selection.item t.1).panel.sectors,(n.scan.Selection.item t.1).panel.gate⟩
  exact Display.SectorTuple.physicalTuple_tag_relation n.restart.valid
    (Pauli.Physical.matrices (n.restart.sites.position t.1)) codes.line codes.code
    block codes.tag codes.read sector

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
