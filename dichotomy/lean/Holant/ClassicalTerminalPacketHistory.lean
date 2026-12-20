import Holant.MachineCut
import Holant.MachineFuseChoices
import Holant.ClassicalHistoryCatalog
import Holant.ClassicalHistoryDependentLines
import Holant.ClassicalCombinedCatalog
import Holant.ClassicalSignal
import Holant.ClassicalTerminalLineExhaustion
import Holant.ClassicalRouteAnchor

/-! A single finite physical history carries every recovered packet on an
incidence. It also retains a chosen sector witness, allowing subsequent
line comparisons to use the same physical history. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Classical Kronecker

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} {p : Σ v,I v} (W : N.Profile p) (F : W.Packets)
  (H : Physical S)

abbrev MarkedSlot := {q : W.J × W.L.I // W.Marked q.1 q.2}

def packetCopy (q : W.MarkedSlot) : Op ((B p × B p) × (B p × B p)) :=
  let T := F q.val.1 q.val.2 q.property
  let M := fun a => Slot.action (Slot.chart (W.L.V q.val.1) q.val.2) (T.T.U a)
  Register.control (Channel.outer ∘ M) (Channel.outer ∘ M)

include H in
omit [(p : (v : V) × I v) → DecidableEq (B p)] in
/-- All witnesses are finite and can be joined without changing any of
their selected copy equalities. -/
theorem common_packet_history (anchor : History S) {Y : Type} {Q : Placement C D Y} {R : Op Y}
    (hanchor : anchor.Has Q R) :
    ∃ h : History S, h.Has Q R ∧ ∀ q : W.MarkedSlot,
      h.Copies (N.position p)
        (fun a => Slot.action (Slot.chart (W.L.V q.val.1) q.val.2) ((F q.val.1 q.val.2 q.property).T.U a)) := by
  let _ : Fintype W.MarkedSlot := Fintype.ofFinite _
  obtain ⟨h,ha,hcopy⟩ := History.combine_all H (W.packetCopy F) hanchor (fun q => by
    obtain ⟨history,cert⟩ := (F q.val.1 q.val.2 q.property).physical
    exact ⟨history,cert⟩)
  exact ⟨h,ha,hcopy⟩

end Holant.Pauli.Sites.Profile

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Physical
open scoped Classical

variable {C D I Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype I] [Fintype Y]
  {G : Bundle C} {S : Set (Gate G D)} {A : I → Type} [∀ i,Fintype (A i)]
  {Q : Placement C D Y} {R : Op Y} {h : History S} (H : Physical S)

include H in
omit [Fintype Y] [(i : I) → Fintype (A i)] in
/-- Join packet witnesses even when their physical head spaces differ. -/
theorem combine_all_dependent (P : ∀ i,Placement C D (A i)) (M : ∀ i,Op (A i))
    (anchor : h.Has Q R) (packets : ∀ i,∃ k : History S,k.Has (P i) (M i)) :
    ∃ k : History S,k.Has Q R ∧ ∀ i,k.Has (P i) (M i) := by
  classical
  have build (s : Finset I) : ∃ k : History S,k.Has Q R ∧ ∀ i ∈ s,k.Has (P i) (M i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨h,anchor,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨old,oldAnchor,oldPackets⟩ := ih
      obtain ⟨one,onePacket⟩ := packets i
      refine ⟨old.join one,oldAnchor.append H one,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact onePacket.prepend H old
      · exact (oldPackets j hj).append H one
  obtain ⟨k,ha,hp⟩ := build Finset.univ
  exact ⟨k,ha,fun i => hp i (Finset.mem_univ i)⟩

include H in
omit [Fintype Y] [(i : I) → Fintype (A i)] in
theorem combine_all_dependent_read
    {K T : Type} [Fintype K] [Fintype T] [DecidableEq T]
    {Rplace : Placement C D T} {Rcode : K → Op T} (label : h.J → K)
    (read : Display.Reads S h.P h.E Rplace Rcode label)
    (P : ∀ i,Placement C D (A i)) (M : ∀ i,Op (A i))
    (anchor : h.Has Q R) (packets : ∀ i,∃ k : History S,k.Has (P i) (M i)) :
    ∃ (k : History S) (origin : k.J → K),
      k.Has Q R ∧ origin k.val = label h.val ∧
      Display.Reads S k.P k.E Rplace Rcode origin ∧ ∀ i,k.Has (P i) (M i) := by
  classical
  have build (s : Finset I) : ∃ (k : History S) (origin : k.J → K),
      k.Has Q R ∧ origin k.val = label h.val ∧
      Display.Reads S k.P k.E Rplace Rcode origin ∧ ∀ i ∈ s,k.Has (P i) (M i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨h,label,anchor,rfl,read,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨old,origin,oldAnchor,oldName,oldRead,oldPackets⟩ := ih
      obtain ⟨one,onePacket⟩ := packets i
      refine ⟨old.join one,origin ∘ Prod.fst,oldAnchor.append H one,oldName,
        join_preserves_read H old one origin oldRead,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact onePacket.prepend H old
      · exact (oldPackets j hj).append H one
  obtain ⟨k,origin,ha,hn,hr,hp⟩ := build Finset.univ
  exact ⟨k,origin,ha,hn,hr,fun i => hp i (Finset.mem_univ i)⟩

end Holant.Pauli.History

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Classical Kronecker ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (F : W.Registering)

abbrev MarkedHead := Σ p,(W.item p).MarkedSlot

theorem history_reads_block (H : Physical S) (v : V) (a : W.LabelsAt v) (i : I v) :
    Display.Reads S (W.history H v a).P (W.history H v a).E (N.P v i) (W.E v i)
      (fun labels => labels i) := by
  exact Display.observe H
    (fun j => ⟨(W.item ⟨v,j⟩).panel.sectors,(W.item ⟨v,j⟩).panel.gate⟩) i

theorem history_reads_matrixSector (H : Physical S) (h : History S) (p : Σ v,I v)
    (slot : (W.item p).L.I) (origin : h.J → (W.item p).J)
    (blockRead : Display.Reads S h.P h.E (N.position p) (W.item p).E origin) :
    Display.Reads S h.P h.E (Physical.matrices (N.position p))
      ((W.item p).L.matrixSector slot) origin := by
  let block : Display.Code S (N.position p) (W.item p).E :=
    ⟨(W.item p).panel.sectors,(W.item p).panel.gate⟩
  exact blockRead.control H block
    ((W.item p).L.matrixSector_control H block slot ((W.item p).gates {slot}))

omit [(p : (v : V) × I v) → DecidableEq (B p)] in
/-- All terminal heads use one physical history, including every packet
chosen in the common registering selection. -/
theorem common_terminal_packet_history (H : Physical S) (anchor : History S)
    {Y : Type} [Fintype Y] {Q : Placement C D Y} {R : Op Y} (ha : anchor.Has Q R) :
    ∃ h : History S,h.Has Q R ∧ ∀ t : W.MarkedHead,
      h.Copies (N.position t.1)
        (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
          ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)) := by
  let _ : Fintype W.MarkedHead := Fintype.ofFinite _
  let P (t : W.MarkedHead) := (Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1))
  let M (t : W.MarkedHead) := (W.item t.1).packetCopy (F t.1) t.2
  have all (t : W.MarkedHead) : ∃ h : History S,h.Has (P t) (M t) := by
    exact (F t.1 t.2.val.1 t.2.val.2 t.2.property).physical
  exact History.combine_all_dependent H P M ha all

omit [(p : (v : V) × I v) → DecidableEq (B p)] in
theorem common_terminal_packet_history_read (H : Physical S) (anchor : History S)
    {Y K T : Type} [Fintype Y] [Fintype K] [Fintype T] [DecidableEq T]
    {Q : Placement C D Y} {R : Op Y} (ha : anchor.Has Q R)
    {target : Placement C D T} {sectors : K → Op T} (label : anchor.J → K)
    (read : Display.Reads S anchor.P anchor.E target sectors label) :
    ∃ (h : History S) (origin : h.J → K),h.Has Q R ∧ origin h.val = label anchor.val ∧
      Display.Reads S h.P h.E target sectors origin ∧
      ∀ t : W.MarkedHead,h.Copies (N.position t.1)
        (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
          ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j)) := by
  let _ : Fintype W.MarkedHead := Fintype.ofFinite _
  let P (t : W.MarkedHead) := (Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1))
  let M (t : W.MarkedHead) := (W.item t.1).packetCopy (F t.1) t.2
  have all (t : W.MarkedHead) : ∃ h : History S,h.Has (P t) (M t) := by
    exact (F t.1 t.2.val.1 t.2.val.2 t.2.property).physical
  exact History.combine_all_dependent_read H label read P M ha all

/-- One packet history can be paired with every block labelling of a
vertex.  Only the selected history value changes; all packet witnesses
come from the same second history. -/
theorem all_sector_packet_source (H : Physical S) (v : V) (initial : W.LabelsAt v) :
    ∃ packets : History S,
      (∀ a : W.LabelsAt v,∀ t : W.MarkedHead,
        ((W.history H v a).join packets).Copies (N.position t.1)
          (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
            ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j))) ∧
      ∀ (a : W.LabelsAt v) (i : I v),
        Display.Reads S ((W.history H v a).join packets).P ((W.history H v a).join packets).E
          (N.P v i) (W.E v i) (fun j => j.1 i) := by
  let first := W.history H v initial
  obtain ⟨packets,_,copies⟩ := W.common_terminal_packet_history F H first first.has
  refine ⟨packets,?_,?_⟩
  · intro a t
    exact (copies t).prepend H (W.history H v a)
  · intro a i
    exact History.join_preserves_read H (W.history H v a) packets (fun labels => labels i)
      (W.history_reads_block H v a i)

/-- Produce the physical line code at one actual terminal head, together
with its read of the original block sector. -/
theorem terminal_head_line_code (H : Physical S) (h : History S) (t : W.MarkedHead)
    {K : Type} [Fintype K] {Y : Type} [Fintype Y] [DecidableEq Y]
    {target : Placement C D Y} {blocks : K → Op Y} (origin : h.J → K)
    (blockRead : Display.Reads S h.P h.E target blocks origin)
    {L : h.J → Type} [∀ j,Fintype (L j)]
    (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (lineCopy : (h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
      (Register.control h.E (fun j => Register.control (line j) (line j)))) :
    Display.Code S (h.P.pair (Physical.matrices (N.position t.1)))
      (Display.taggedLine (E := h.E) line) ∧
    Display.Reads S (h.P.pair (Physical.matrices (N.position t.1)))
      (Display.taggedLine (E := h.E) line) target blocks (origin ∘ Sigma.fst) := by
  exact ⟨Display.taggedLine_code line H h.code lineSectors lineCopy,
    Display.taggedLine_reads_block_general line H h.code lineSectors lineCopy origin blockRead⟩

/-- Merge all history copies of a terminal line and read the block tag
from the line's physical marginal. -/
theorem terminal_head_merged_line_code (H : Physical S) (h : History S) (t : W.MarkedHead)
    {K : Type} [Fintype K] {blocks : K → Op (B t.1)}
    (blockCode : Display.Code S (N.position t.1) blocks)
    {L : h.J → Type} [∀ j,Fintype (L j)]
    (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (lineCopy : (h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
      (Register.control h.E (fun j => Register.control (line j) (line j))))
    (tag : Conditional.Name (Display.flattenedLine line) → K)
    (weight : Conditional.Name (Display.flattenedLine line) → ℂ)
    (positive : ∀ p,0 < weight p)
    (marginal : ∀ p,Channel.left (Conditional.named (Display.flattenedLine line) p) =
      weight p • blocks (tag p)) :
    Display.Code S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line)) ∧
    Display.Reads S (Physical.matrices (N.position t.1)) (Conditional.named (Display.flattenedLine line))
      (N.position t.1) blocks tag := by
  have code := (Display.mergedLine_code line H h.code lineSectors lineCopy).1
  exact ⟨code,Display.Code.reads_marginal H code blockCode tag weight positive marginal⟩

def headPacketProjector (t : W.MarkedHead) : Op ((B t.1 × B t.1) × (B t.1 × B t.1)) :=
  let U := Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2
  let T := (F t.1 t.2.val.1 t.2.val.2 t.2.property).T
  expand (Slot.Hilbert.lift U ⊗ₖ Slot.Hilbert.lift U)
    (Register.control T.lineProjector T.lineProjector)

/-- The actual packet copy is extended to all history branches after
physically guarding every branch by its own terminal matrix sector. -/
theorem headPacket_guarded_branches (H : Physical S) (h : History S) (t : W.MarkedHead)
    (origin : h.J → (W.item t.1).J) (selected : origin h.val = t.2.val.1)
    (guardRead : Display.Reads S h.P h.E (Physical.matrices (N.position t.1))
      ((W.item t.1).L.matrixSector t.2.val.2) origin)
    (copies : h.Copies (N.position t.1)
      (fun j => Slot.action (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
        ((F t.1 t.2.val.1 t.2.val.2 t.2.property).T.U j))) :
    ∃ gate : h.J → Op ((B t.1 × B t.1) × (B t.1 × B t.1)),
      (h.P.pair ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))).Allows S
        (Register.control h.E gate) ∧ gate h.val = W.headPacketProjector F t ∧
      (∀ j,(gate j).PosSemidef) ∧
      (∀ j,((W.item t.1).L.matrixSector t.2.val.2 (origin j) ⊗ₖ
        (W.item t.1).L.matrixSector t.2.val.2 (origin j)) * gate j = gate j) ∧
      ∀ j,gate j = 0 ∨ ∃ (c : ℂ) (B' : Channel.Blocks (B t.1 × B t.1) (B t.1 × B t.1)),
        c ≠ 0 ∧ B'.rho = c • gate j := by
  let U := Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2
  let T := (F t.1 t.2.val.1 t.2.val.2 t.2.property).T
  have iso : Uᴴ * U = 1 := Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2
  have seen : h.Has ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
      (W.headPacketProjector F t) := (History.copied_iff U T).mpr copies
  apply History.guarded_branch_squares H h
    ((W.item t.1).L.matrix_sectors t.2.val.2 (W.item t.1).panel.sectors) origin guardRead seen
  · exact Slot.Hilbert.packetCopy_square U T iso
  · rw [selected]
    exact Slot.Hilbert.packetCopy_guard_both U T iso

def headPacketLine (t : W.MarkedHead)
    (i : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n) : Op (B t.1 × B t.1) :=
  Slot.Hilbert.packetLine (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
    (F t.1 t.2.val.1 t.2.val.2 t.2.property).T i

omit [DecidableEq D] [Nonempty D] [(p : (v : V) × I v) → DecidableEq (B p)] in
theorem headPacketProjector_eq_copy (t : W.MarkedHead) :
    W.headPacketProjector F t = Register.control (W.headPacketLine F t) (W.headPacketLine F t) := by
  exact (MatchedSpace.control_expand
    (A := Slot.Hilbert.lift (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2))
    (F t.1 t.2.val.1 t.2.val.2 t.2.property).T.lineProjector).symm

omit [DecidableEq D] [Nonempty D] in
/-- Equality of copy gates gives the bijection between selected branch
names and the actual packet lines. -/
theorem headPacketLine_copy_equiv (h : History S) (t : W.MarkedHead)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (selectedCopy : Register.control (line h.val) (line h.val) = W.headPacketProjector F t) :
    ∃ e : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃ L h.val,
      ∀ i,line h.val (e i) = W.headPacketLine F t i := by
  have actual : Conditional.Sectors (W.headPacketLine F t) :=
    Slot.Hilbert.packetLine_sectors _ _ (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2)
  have a : Oracle.Chart.Cut (W.headPacketLine F t) := ⟨actual.idem,actual.orth,actual.live⟩
  have b : Oracle.Chart.Cut (line h.val) :=
    ⟨(lineSectors h.val).idem,(lineSectors h.val).orth,(lineSectors h.val).live⟩
  have same : Oracle.Chart.Cut.copy (W.headPacketLine F t) = Oracle.Chart.Cut.copy (line h.val) := by
    change Register.control (W.headPacketLine F t) (W.headPacketLine F t) =
      Register.control (line h.val) (line h.val)
    exact (W.headPacketProjector_eq_copy F t).symm.trans selectedCopy.symm
  obtain ⟨e,eq⟩ := Oracle.Chart.Cut.unique a b same
  exact ⟨e,fun i => (eq i).symm⟩

omit [DecidableEq D] [Nonempty D] in
theorem headPacketLine_covered_of_copy (h : History S) (t : W.MarkedHead)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (selectedCopy : Register.control (line h.val) (line h.val) = W.headPacketProjector F t) :
    ∀ i,∃ j : L h.val,line h.val j = W.headPacketLine F t i := by
  obtain ⟨e,eq⟩ := W.headPacketLine_copy_equiv F h t line lineSectors selectedCopy
  exact fun i => ⟨e i,eq i⟩

omit [DecidableEq D] [Nonempty D] in
theorem headPacketLine_selected_tags (h : History S) (t : W.MarkedHead)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (selectedCopy : Register.control (line h.val) (line h.val) = W.headPacketProjector F t)
    (tag : Conditional.Name (Display.flattenedLine line) → (W.item t.1).J)
    (weight : Conditional.Name (Display.flattenedLine line) → ℂ)
    (positive : ∀ p,0 < weight p)
    (marginal : ∀ p,Channel.left (Conditional.named (Display.flattenedLine line) p) =
      weight p • (W.item t.1).E (tag p)) :
    ∀ j : L h.val,tag (Display.flattenedLineName line lineSectors ⟨h.val,j⟩) = t.2.val.1 := by
  obtain ⟨e,eq⟩ := W.headPacketLine_copy_equiv F h t line lineSectors selectedCopy
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  let name := Display.flattenedLineName line lineSectors ⟨h.val,e i⟩
  have actual : Channel.left (Conditional.named (Display.flattenedLine line) name) =
      History.normalizer ((W.item t.1).L.T t.2.val.1 t.2.val.2)
        (Slot.rest ((W.item t.1).L.T t.2.val.1) t.2.val.2) • (W.item t.1).E t.2.val.1 := by
    change Channel.left (line h.val (e i)) = _
    rw [eq i]
    have one := Slot.Hilbert.packetLine_marginal
      (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
      (F t.1 t.2.val.1 t.2.val.2 t.2.property).T
      (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2) i
    erw [(W.item t.1).L.position_range t.2.val.2 t.2.val.1] at one
    exact one
  exact (W.item t.1).panel.sectors.tag_of_smul_eq (positive name).ne' ((marginal name).symm.trans actual)

omit [DecidableEq D] [Nonempty D] [(p : (v : V) × I v) → DecidableEq (B p)] in
/-- A selected physical head packet gives all and only the merged
catalogue lines of its physical matrix sector. -/
theorem headPacketLine_catalogue_equiv (t : W.MarkedHead)
    {J K : Type} [Fintype J] (Q : J → Op (B t.1 × B t.1)) (tag : J → K) (sector : K)
    (catalogue : Conditional.Sectors Q)
    (supported : ∀ j,tag j = sector →
      (W.item t.1).L.matrixSector t.2.val.2 t.2.val.1 * Q j = Q j)
    (included : ∀ i,∃ j,tag j = sector ∧ W.headPacketLine F t i = Q j) :
    ∃ e : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃ {j // tag j = sector},
      ∀ i,W.headPacketLine F t i = Q (e i).val := by
  apply Slot.Hilbert.packetLine_catalogue_equiv
    (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
    (F t.1 t.2.val.1 t.2.val.2 t.2.property).T Q tag sector
    (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2) catalogue
  · exact supported
  · exact included

/-- The selected branch supplies the inclusion needed for the packet to
merged-catalogue bijection. -/
theorem headPacketLine_merged_equiv (H : Physical S) (h : History S) (t : W.MarkedHead)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (lineCopy : (h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
      (Register.control h.E (fun j => Register.control (line j) (line j))))
    {K : Type} (tag : Conditional.Name (Display.flattenedLine line) → K) (sector : K)
    (supported : ∀ j,tag j = sector →
      (W.item t.1).L.matrixSector t.2.val.2 t.2.val.1 *
        Conditional.named (Display.flattenedLine line) j = Conditional.named (Display.flattenedLine line) j)
    (selected : ∀ i,∃ j : L h.val,line h.val j = W.headPacketLine F t i)
    (tagSelected : ∀ j : L h.val,tag (Display.flattenedLineName line lineSectors ⟨h.val,j⟩) = sector) :
    ∃ e : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃
        {j : Conditional.Name (Display.flattenedLine line) // tag j = sector},
      ∀ i,W.headPacketLine F t i = Conditional.named (Display.flattenedLine line) (e i).val := by
  have merged := Display.mergedLine_code line H h.code lineSectors lineCopy
  apply W.headPacketLine_catalogue_equiv F t (Conditional.named (Display.flattenedLine line))
    tag sector merged.1.sectors supported
  intro i
  obtain ⟨j,eq⟩ := selected i
  exact ⟨Display.flattenedLineName line lineSectors ⟨h.val,j⟩,tagSelected j,eq.symm⟩

/-- The copy gate and physical marginal determine the packet bijection;
only support in the observed terminal matrix sector is needed. -/
theorem headPacketLine_merged_complete (H : Physical S) (h : History S) (t : W.MarkedHead)
    {L : h.J → Type} [∀ j,Fintype (L j)] (line : ∀ j,L j → Op (B t.1 × B t.1))
    (lineSectors : ∀ j,Conditional.Sectors (line j))
    (lineCopy : (h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
      (Register.control h.E (fun j => Register.control (line j) (line j))))
    (selectedCopy : Register.control (line h.val) (line h.val) = W.headPacketProjector F t)
    (tag : Conditional.Name (Display.flattenedLine line) → (W.item t.1).J)
    (weight : Conditional.Name (Display.flattenedLine line) → ℂ)
    (positive : ∀ p,0 < weight p)
    (marginal : ∀ p,Channel.left (Conditional.named (Display.flattenedLine line) p) =
      weight p • (W.item t.1).E (tag p))
    (supported : ∀ j,tag j = t.2.val.1 →
      (W.item t.1).L.matrixSector t.2.val.2 t.2.val.1 *
        Conditional.named (Display.flattenedLine line) j = Conditional.named (Display.flattenedLine line) j) :
    ∃ e : Fin (F t.1 t.2.val.1 t.2.val.2 t.2.property).n ≃
        {j : Conditional.Name (Display.flattenedLine line) // tag j = t.2.val.1},
      ∀ i,W.headPacketLine F t i = Conditional.named (Display.flattenedLine line) (e i).val :=
  W.headPacketLine_merged_equiv F H h t line lineSectors lineCopy tag t.2.val.1 supported
    (W.headPacketLine_covered_of_copy F h t line lineSectors selectedCopy)
    (W.headPacketLine_selected_tags F h t line lineSectors selectedCopy tag weight positive marginal)

/-- Every selected terminal packet has a physical copy catalogue, and
all of their readers are controlled by the same joined history. -/
theorem common_terminal_packet_catalogs (H : Physical S) (anchor : History S)
    {Y : Type} [Fintype Y] {Q : Placement C D Y} {R : Op Y} (ha : anchor.Has Q R) :
    ∃ h : History S,h.Has Q R ∧ ∀ t : W.MarkedHead,
      ∃ Z : h.J → Op ((B t.1 × B t.1) × (B t.1 × B t.1)),
        Display.Code S ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
          (Conditional.named Z) ∧
        (h.P.pair ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))).Allows S
          (Reader.controlled h.E (Conditional.named Z) (Conditional.relation Z)) ∧
        ∃ name : Conditional.Name Z,Conditional.named Z name = W.headPacketProjector F t := by
  obtain ⟨h,anchored,copies⟩ := W.common_terminal_packet_history F H anchor ha
  refine ⟨h,anchored,fun t => ?_⟩
  exact History.Copies.projection_catalog H
    (Slot.chart ((W.item t.1).L.V t.2.val.1) t.2.val.2)
    (F t.1 t.2.val.1 t.2.val.2 t.2.property).T
    (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2) (copies t)

section PacketCatalogue

variable (h : History S)
  (Z : ∀ t : W.MarkedHead,h.J → Op ((B t.1 × B t.1) × (B t.1 × B t.1)))

local instance packetNameFinite (t : W.MarkedHead) : Fintype (Conditional.Name (Z t)) :=
  Fintype.ofFinite _

/-- Assemble the individual terminal-head copy codes into one physical
catalogue indexed by the actual marked head and slot. -/
def terminalPacketCopyCatalog
    (codes : ∀ t,Display.Code S
      ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
      (Conditional.named (Z t))) :
    Display.Catalog S (fun t : W.MarkedHead => Conditional.Name (Z t)) where
  A t := (B t.1 × B t.1) × (B t.1 × B t.1)
  finite _ := inferInstance
  decide _ := inferInstance
  occupied _ := inferInstance
  P t := (Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1))
  E t := Conditional.named (Z t)
  code := codes

local instance packetHistoryFinite (t : Unit ⊕ W.MarkedHead) :
    Fintype (Sum.elim (fun _ : Unit => h.J) (fun t => Conditional.Name (Z t)) t) := by
  cases t with
  | inl u => exact inferInstanceAs (Fintype h.J)
  | inr p => exact (inferInstance : Fintype (Conditional.Name (Z p)))

/-- The joined history and all terminal copy registers inhabit the same
physical catalogue, so their recorded comparison is a classical relation. -/
def terminalPacketHistoryCatalog
    (codes : ∀ t,Display.Code S
      ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
      (Conditional.named (Z t))) :
    Display.Catalog S (Sum.elim (fun _ : Unit => h.J) (fun t => Conditional.Name (Z t))) :=
  (History.historyCatalog h).combined (W.terminalPacketCopyCatalog h Z codes)

def packetHistorySort (t : W.MarkedHead) : Bool → Unit ⊕ W.MarkedHead
  | false => .inl ()
  | true => .inr t

attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
  Display.Catalog.occupiedTuple

/-- The history-to-packet comparison is available in the very same
physical catalogue as both of its labels. -/
theorem packetHistoryRelation_has
    (H : Physical S)
    (codes : ∀ t,Display.Code S
      ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
      (Conditional.named (Z t)))
    (relations : ∀ t,(h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
        (Reader.controlled h.E (Conditional.named (Z t)) (Conditional.relation (Z t))))
    (t : W.MarkedHead) :
    ((W.terminalPacketHistoryCatalog h Z codes).family H).has (W.packetHistorySort t)
      (fun row => Conditional.relation (Z t) (row false) (row true)) := by
  let C := W.terminalPacketHistoryCatalog h Z codes
  exact C.binary (s := W.packetHistorySort t) (x := fun row => row false)
    (y := fun row => row true) (w := Conditional.relation (Z t))
    H h.code (codes t) (C.watch H (W.packetHistorySort t) false)
    (C.watch H (W.packetHistorySort t) true) (relations t)

theorem packetHistoryRelation_realizes {O K : Type} [CommRing O] [Field K]
    (φ : O →+* ℂ) (ρ : O →+* K) (H : Physical S)
    (codes : ∀ t,Display.Code S
      ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
      (Conditional.named (Z t)))
    (relations : ∀ t,(h.P.pair ((Physical.matrices (N.position t.1)).pair
      (Physical.matrices (N.position t.1)))).Allows S
        (Reader.controlled h.E (Conditional.named (Z t)) (Conditional.relation (Z t))))
    (t : W.MarkedHead) :
    (((W.terminalPacketHistoryCatalog h Z codes).family H).integral φ).Realizes ρ (W.packetHistorySort t)
      {row | Z t (row false) = Conditional.named (Z t) (row true)} := by
  apply (W.terminalPacketHistoryCatalog h Z codes).support φ ρ H
    (W.packetHistoryRelation_has h Z H codes relations t)
  intro row
  simp [Conditional.relation]

end PacketCatalogue

theorem exists_terminal_packet_copy_catalog (H : Physical S) (anchor : History S)
    {Y : Type} [Fintype Y] {Q : Placement C D Y} {R : Op Y} (ha : anchor.Has Q R) :
    ∃ (h : History S)
      (Z : ∀ t : W.MarkedHead,h.J → Op ((B t.1 × B t.1) × (B t.1 × B t.1)))
      (_ : ∀ t,Display.Code S
        ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))
        (Conditional.named (Z t))),
      h.Has Q R ∧
      (∀ t,(h.P.pair ((Physical.matrices (N.position t.1)).pair (Physical.matrices (N.position t.1)))).Allows S
        (Reader.controlled h.E (Conditional.named (Z t)) (Conditional.relation (Z t)))) ∧
      ∀ t,∃ name : Conditional.Name (Z t),Conditional.named (Z t) name = W.headPacketProjector F t := by
  obtain ⟨h,anchorRead,packets⟩ := W.common_terminal_packet_catalogs F H anchor ha
  choose Z cert using packets
  exact ⟨h,Z,fun t => (cert t).1,anchorRead,fun t => (cert t).2.1,fun t => (cert t).2.2⟩

end Holant.Pauli.Sites.Selection
