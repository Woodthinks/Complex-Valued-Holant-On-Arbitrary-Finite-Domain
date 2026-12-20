import Holant.ClassicalTerminalGuardedLines

/-! A single guarded line system covers all physical sectors of a slot.
Each sector may have its own packet, including a singleton identity packet. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Conditional
open scoped Classical Kronecker

variable {C D A X Y I K : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [Fintype K]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X} {R : Placement C D Y}
  {E : I → Op A} {B : K → Op Y}
  {L : I → Type} [∀ i,Fintype (L i)] (line : ∀ i,L i → Op X)
  (H : Physical S) (history : Code S P E) (block : Code S R B)
  (origin : I → K) (sector : K → Op X)
  (sectorCode : Sectors sector)
  (lineSectors : ∀ i,Sectors (line i))
  (copy : (P.pair (Q.pair Q)).Allows S
    (Register.control E (fun i => Register.control (line i) (line i))))
  (guarded : ∀ i j,sector (origin i) * line i j = line i j)
  (blockRead : Reads S P E R B origin)
  {N : K → Type} [∀ k,Fintype (N k)] (packet : ∀ k,N k → Op X)
  (packetSectors : ∀ k,Sectors (packet k))
  (packetTotal : ∀ k,∑ j,packet k j = sector k)
  (point : K → I) (pointTag : ∀ k,origin (point k) = k)
  (pointCopy : ∀ k,Register.control (line (point k)) (line (point k)) =
    Register.control (packet k) (packet k))

include H history block sectorCode lineSectors copy guarded blockRead packetSectors packetTotal pointTag pointCopy in
/-- The output is one physical Code for the whole slot. Its block read
and all sector-specific packet numberings use the same names. -/
theorem allSector_line_catalogue :
    let names := Conditional.named (flattenedLine line)
    let tag := guardedLineTag line origin
    Code S Q names ∧ Reads S Q names R B tag ∧
      ∀ k,∃ e : N k ≃ {name : Conditional.Name (flattenedLine line) // tag name = k},
        ∀ j,packet k j = names (e j).val := by
  let tag := guardedLineTag line origin
  let tagged := taggedLine_code line H history lineSectors copy
  have merged := mergedLine_code line H history lineSectors copy
  have readBlock := taggedLine_reads_block_general line H history lineSectors copy origin blockRead
  have aligned (p : Σ i,L i) : (origin ∘ Sigma.fst) p = tag (flattenedLineName line lineSectors p) :=
    (guardedLineTag_aligned line lineSectors sectorCode origin guarded p).symm
  have readMerged : Reads S Q (named (flattenedLine line)) R B tag :=
    Reads.factor_surjective H tagged merged.1 block (flattenedLineName line lineSectors)
      (origin ∘ Sigma.fst) tag merged.2 readBlock (flattenedLineName_surjective line lineSectors) aligned
  refine ⟨merged.1,readMerged,fun k => ?_⟩
  have a : Oracle.Chart.Cut (packet k) :=
    ⟨(packetSectors k).idem,(packetSectors k).orth,(packetSectors k).live⟩
  have b : Oracle.Chart.Cut (line (point k)) :=
    ⟨(lineSectors (point k)).idem,(lineSectors (point k)).orth,(lineSectors (point k)).live⟩
  have same : Oracle.Chart.Cut.copy (packet k) = Oracle.Chart.Cut.copy (line (point k)) := by
    change Register.control (packet k) (packet k) =
      Register.control (line (point k)) (line (point k))
    exact (pointCopy k).symm
  obtain ⟨matchLines,matchEq⟩ := Oracle.Chart.Cut.unique a b same
  apply Conditional.complete_tagged_packet tag k (packetSectors k) merged.1.sectors (packetTotal k)
  · intro name eq
    rw [← eq]
    exact guardedLineTag_supported line lineSectors sectorCode origin guarded name
  · intro j
    let p : Σ i,L i := ⟨point k,matchLines j⟩
    refine ⟨flattenedLineName line lineSectors p,?_,?_⟩
    · exact (guardedLineTag_aligned line lineSectors sectorCode origin guarded p).trans (pointTag k)
    · exact matchEq j

end Holant.Pauli.Display
