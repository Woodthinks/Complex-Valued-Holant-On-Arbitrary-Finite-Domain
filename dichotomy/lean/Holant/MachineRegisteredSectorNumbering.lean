import Holant.MachineRegisteredOrdinalPhysical
import Holant.ResidueBookedSectorCodes
import Holant.ClassicalCatalogRelabel

/-! Number each real sector with its packet first. Unmarked sectors
use the identity names themselves, making the zero digit the only
legal one when that sector is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Cook.Directed Pauli Pauli.Sites.Selection Many.Restart RegisteredReset
open scoped Classical Kronecker
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Channel.Filtration.Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

def SectorCodes.UniqueIdentity {t : n.scan.Selection.MarkedHead}
    (codes : SectorCodes (n := n) t) : Prop :=
  ∀ sector,¬(n.scan.Selection.item t.1).Marked sector t.2.val.2 →
    ∀ u v,codes.tag sector u = sector → codes.tag sector v = sector → u = v

include book in
theorem exact_sector_codes (t : n.scan.Selection.MarkedHead)
    (initial : n.scan.Selection.LabelsAt t.1.1) :
    ∃ codes : SectorCodes (n := n) t,codes.UniqueIdentity := by
  have slots : ∀ sector : (n.scan.Selection.item t.1).J,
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
            line name = Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E) sector) ∧
        (¬(n.scan.Selection.item t.1).Marked sector t.2.val.2 →
          ∀ u v,tag u = sector → tag v = sector → u = v) := by
    intro sector
    by_cases mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2
    · obtain ⟨L,finite,line,tag,code,read,packet,identity⟩ :=
        book.terminal_slot_sector_codes t initial sector
      exact ⟨L,finite,line,tag,code,read,packet,identity,fun absent => (absent mark).elim⟩
    · let block : Display.Code n.restart.pool (n.restart.sites.position t.1)
          (n.scan.Selection.item t.1).E :=
          ⟨(n.scan.Selection.item t.1).panel.sectors,(n.scan.Selection.item t.1).panel.gate⟩
      exact ⟨(n.scan.Selection.item t.1).J,inferInstance,
        Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E),id,
        block.matrixIdentity_code n.restart.valid,block.matrixIdentity_reads_physical n.restart.valid,
        fun h => (mark h).elim,fun _ => ⟨sector,rfl,rfl⟩,fun _ _ _ hu hv => hu.trans hv.symm⟩
  choose name finite line tag properties using slots
  exact ⟨{ Name := name
           finite := finite
           line := line
           tag := tag
           code := fun j => (properties j).1
           read := fun j => (properties j).2.1
           packet := fun j => (properties j).2.2.1
           identity := fun j => (properties j).2.2.2.1 },
    fun j => (properties j).2.2.2.2⟩

namespace SectorCodes

variable {r m : ℕ} {t : n.scan.Selection.MarkedHead} (codes : SectorCodes (n := n) t)
  (place : (n.scan.Selection.item t.1).J ↪ Fin r) (s : Ordinal.Sizes r m)

def Ordered (sector : (n.scan.Selection.item t.1).J)
    (e : Fin ((s (place sector)).val + 1) ≃ codes.Name sector) : Prop :=
  (∀ mark : (n.scan.Selection.item t.1).Marked sector t.2.val.2,
    let head : n.scan.Selection.MarkedHead := ⟨t.1,⟨⟨sector,t.2.val.2⟩,mark⟩⟩
    let packet := (Pauli.Sites.Selection.packets n.placement.charts) head.1 head.2.val.1 head.2.val.2 head.2.property
    ∃ short : packet.n ≤ (s (place sector)).val + 1,
      (∀ i,codes.line sector (e (Fin.castLE short i)) =
        n.scan.Selection.headPacketLine (Pauli.Sites.Selection.packets n.placement.charts) head i) ∧
      (∀ u,codes.tag sector (e u) = sector ↔ u.val < packet.n)) ∧
  (¬(n.scan.Selection.item t.1).Marked sector t.2.val.2 →
    codes.line sector (e 0) = Display.Code.matrixIdentity (E := (n.scan.Selection.item t.1).E) sector ∧
    ∀ u,codes.tag sector (e u) = sector ↔ u = 0)

theorem ordered_exists (unique : codes.UniqueIdentity)
    (count : ∀ j,Fintype.card (codes.Name j) = (s (place j)).val + 1) :
    ∃ number : ∀ j,Fin ((s (place j)).val + 1) ≃ codes.Name j,
      ∀ j,codes.Ordered place s j (number j) := by
  apply Classical.axiomOfChoice
  intro j
  by_cases mark : (n.scan.Selection.item t.1).Marked j t.2.val.2
  · obtain ⟨packet,line⟩ := codes.packet j mark
    obtain ⟨short,e,eq,active⟩ := Ordinal.number_tagged s (place j)
      (codes.tag j) j (count j) packet
    refine ⟨e,?_,fun off => (off mark).elim⟩
    intro h
    have same : h = mark := Subsingleton.elim _ _
    cases same
    refine ⟨short,fun i => ?_,active⟩
    rw [eq]
    exact (line i).symm
  · obtain ⟨a,ha,line⟩ := codes.identity j mark
    let singleton := Ordinal.identity_packet (codes.tag j) j a ha
      (fun b hb => unique j mark b a hb ha)
    obtain ⟨short,e,eq,active⟩ := Ordinal.number_tagged s (place j)
      (codes.tag j) j (count j) singleton
    refine ⟨e,fun h => (mark h).elim,fun _ => ⟨?_,fun u => ?_⟩⟩
    · have start : e 0 = a := eq 0
      rw [start,line]
    · rw [active,Fin.ext_iff]
      change u.val < 1 ↔ u.val = 0
      omega

variable (padded : ∀ i,i ∉ Set.range place → (s i).val = 0)
  (number : ∀ j,Fin ((s (place j)).val + 1) ≃ codes.Name j)

theorem numbered_code :
    Display.Code n.restart.pool (codes.catalogue.place id)
      (codes.catalogue.sectors id ∘ Ordinal.physical place s padded number) :=
  codes.tuple_code.rename (Ordinal.physical place s padded number)

theorem numbered_tag_relation (sector : (n.scan.Selection.item t.1).J) :
    ((n.restart.sites.position t.1).pair (codes.catalogue.place id)).Allows n.restart.pool
      (Pauli.Reader.controlled (n.scan.Selection.item t.1).E
        (codes.catalogue.sectors id ∘ Ordinal.physical place s padded number)
        (fun block u => if block = codes.tag sector
          (number sector (Ordinal.selected s (place sector) u)) then 1 else 0)) := by
  let e := Ordinal.physical place s padded number
  have same (block : (n.scan.Selection.item t.1).J) :
      (∑ u : Ordinal.Letter s,
        (if block = codes.tag sector (number sector (Ordinal.selected s (place sector) u))
          then (1 : ℂ) else 0) •
        ((n.scan.Selection.item t.1).E block ⊗ₖ codes.catalogue.sectors id (e u))) =
      ∑ row,(if block = codes.tag sector (row sector) then (1 : ℂ) else 0) •
        ((n.scan.Selection.item t.1).E block ⊗ₖ codes.catalogue.sectors id row) :=
    e.sum_comp (fun row => (if block = codes.tag sector (row sector) then (1 : ℂ) else 0) •
      ((n.scan.Selection.item t.1).E block ⊗ₖ codes.catalogue.sectors id row))
  have gate := codes.tuple_tag_relation sector
  unfold Pauli.Reader.controlled at gate ⊢
  convert gate using 1
  exact Finset.sum_congr rfl fun block _ => same block

end SectorCodes
end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
