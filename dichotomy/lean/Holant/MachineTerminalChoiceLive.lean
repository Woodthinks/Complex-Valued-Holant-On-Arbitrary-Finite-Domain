import Holant.MachineTerminalPortLiveEquiv
import Holant.ListFunction
import Holant.MachineTerminalSectorRead

/-! Test the actual compressed input row at a selected vertex. A zero
row makes the current global wire choice contribute zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Book Oracle.Chart
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x,Field (L x)] [∀ x,Algebra (S x).K (L x)]
  {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (choice : ∀ x,(S x).C → Fin b)

def vertexSector (x : X) (i : (S x).I (v x)) : Fin b :=
  choice x (edge (S x).pin (v x) i)

def terminalVertexLive (x : X) : Prop :=
  ∃ digits : (S x).I (v x) → Fin (Fintype.card D),
    terminalPortSectorValue F v (vertexSector v choice) x digits ≠ 0

omit [Nonempty D] [NeZero b] in
theorem terminalVertex_value_on_carriers (x : X)
    (z : ∀ i : (S x).I (v x),sectorCoordinate F x (edge (S x).pin (v x) i)
      (choice x (edge (S x).pin (v x) i))) :
    terminalPortSectorValue F v (vertexSector v choice) x
      (fun i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩
        (choice x (edge (S x).pin (v x) i)) (z i)) =
      (S x).terminalSectorTable (algebraMap (S x).K (L x))
        (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (choice x) (v x) z := by
  unfold terminalPortSectorValue terminalSectorTable compressActive
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (· * algebraMap (S x).K (L x) ((S x).table (v x) t))
  apply Finset.prod_congr rfl
  intro i _
  let w := edge (S x).pin (v x) i
  by_cases side : dual (S x).pin (v x) i = true
  · simp [incidenceWrite,side]
    exact F.paddedU_entry ⟨x,w⟩ (choice x w) (t i) (z i)
  · simp [incidenceWrite,side]
    exact F.paddedV_entry ⟨x,w⟩ (choice x w) (t i) (z i)

omit [Nonempty D] [NeZero b] in
theorem terminalSectorValue_zero_of_dead_vertex (x : X) (dead : ¬terminalVertexLive F v choice x) :
    (S x).terminalSectorValue (algebraMap (S x).K (L x))
      (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (choice x) = 0 := by
  unfold terminalSectorValue
  apply Finset.sum_eq_zero
  intro z hz
  apply Finset.prod_eq_zero (Finset.mem_univ (v x))
  by_contra nonzero
  apply dead
  refine ⟨fun i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩
    (choice x (edge (S x).pin (v x) i)) (z (edge (S x).pin (v x) i)),?_⟩
  rw [terminalVertex_value_on_carriers]
  exact nonzero

omit [Nonempty D] [NeZero b] in
theorem InputData.read_vertex_sectors (h : InputData enc S)
    (node : Read enc (fun x => (S x).nodes) v)
    (choices : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice) :
    Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b)))
      (vertexSector v choice) := by
  have ports := h.pos id v (.identity _) node
  apply Book.tabulate ports
  intro Y code r i hr hi
  obtain ⟨wire,side⟩ := h.pin r (fun y => v (r y)) i hr (node.read r hr) hi
  exact Book.lookup (h.wires.read r hr) (choices.read r hr) wire

theorem InputData.read_terminal_vertex_live (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (choices : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    {m : ℕ} (arity : ∀ x,Fintype.card ((S x).I (v x)) ≤ m) :
    Tests enc (terminalVertexLive F v choice) := by
  have ports := h.pos id v (.identity _) node
  have sector := h.read_vertex_sectors v choice node choices
  have words : Listable enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) := by
    apply Book.list_functions ports
      (fun x => (Book.length (fun x => (S x).pos (v x)) x).le.trans (arity x))
    intro Y code r i hr hi
    exact Book.list_fixed (Fin (Fintype.card D)) code
  apply Book.any words
  intro Y code r digits hr hd
  let up : HeadRequest (S ∘ r) → HeadRequest S := fun w => ⟨r w.1,w.2⟩
  have access : Computes ((wireIndex (S ∘ r)).inspect code)
      (fun w => (wireIndex S).inspect enc (up w)) :=
    (wireIndex S).call (hr.read Sigma.fst (wireIndex (S ∘ r)).origin) (wireIndex (S ∘ r)).element
  let F' : SectorFrames ((wireIndex (fun y => S (r y))).inspect code)
      ((f.pull r).pull Sigma.fst) (fun w => P (up w)) := F.read up access
  have read := InputData.read_terminal_port_sector (D:=D) (S := fun y => S (r y)) (L := fun y => L (r y))
    (enc := code) (f := f.pull r) (P := fun w => P (up w)) F'
    (fun y => v (r y)) (fun y => vertexSector v choice (r y)) digits
    (h.read r hr) (extension.read r hr)
    (node.read r hr) (sector.read r hr) hd
  exact (read.eq (extension.field.read r hr).zero).not

def terminalChoiceVertexValue (x : X) (node : (S x).W)
    (digits : (S x).I node → Fin (Fintype.card D)) : L x :=
  ∑ t : (S x).I node → D,
    (∏ i,if dual (S x).pin node i then
      F.paddedU ⟨x,edge (S x).pin node i⟩ (choice x (edge (S x).pin node i)) (t i) (digits i)
    else F.paddedV ⟨x,edge (S x).pin node i⟩ (choice x (edge (S x).pin node i)) (digits i) (t i)) *
      algebraMap (S x).K (L x) ((S x).table node t)

def terminalChoiceLive (x : X) : Prop :=
  ∀ node : (S x).W,∃ digits : (S x).I node → Fin (Fintype.card D),
    terminalChoiceVertexValue F choice x node digits ≠ 0

omit [Nonempty D] [NeZero b] in
theorem dead_choice_has_vertex (x : X) (dead : ¬terminalChoiceLive F choice x) :
    Nonempty (Fin (S x).nodes.entries.length) := by
  by_contra none
  apply dead
  intro node
  exact (none ⟨(S x).nodes.order node⟩).elim

omit [Nonempty D] [NeZero b] in
theorem terminalChoiceValue_on_carriers (x : X) (node : (S x).W)
    (z : ∀ i : (S x).I node,sectorCoordinate F x (edge (S x).pin node i)
      (choice x (edge (S x).pin node i))) :
    terminalChoiceVertexValue F choice x node
      (fun i => F.padLetter ⟨x,edge (S x).pin node i⟩
        (choice x (edge (S x).pin node i)) (z i)) =
      (S x).terminalSectorTable (algebraMap (S x).K (L x))
        (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (choice x) node z := by
  unfold terminalChoiceVertexValue terminalSectorTable compressActive
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (· * algebraMap (S x).K (L x) ((S x).table node t))
  apply Finset.prod_congr rfl
  intro i _
  let w := edge (S x).pin node i
  by_cases side : dual (S x).pin node i = true
  · simp only [incidenceWrite,ite_eq_left side,Matrix.transpose_apply]
    exact F.paddedU_entry ⟨x,w⟩ (choice x w) (t i) (z i)
  · simp only [incidenceWrite,ite_eq_right side]
    exact F.paddedV_entry ⟨x,w⟩ (choice x w) (t i) (z i)

omit [Nonempty D] [NeZero b] in
theorem terminalSectorValue_zero_of_dead_choice (x : X) (dead : ¬terminalChoiceLive F choice x) :
    (S x).terminalSectorValue (algebraMap (S x).K (L x))
      (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (choice x) = 0 := by
  have missing : ∃ node : (S x).W,∀ digits,terminalChoiceVertexValue F choice x node digits = 0 := by
    by_contra no
    apply dead
    intro node
    by_contra all
    exact no ⟨node,fun digits => not_not.mp (fun h => all ⟨digits,h⟩)⟩
  obtain ⟨node,zero⟩ := missing
  unfold terminalSectorValue
  apply Finset.sum_eq_zero
  intro z hz
  apply Finset.prod_eq_zero (Finset.mem_univ node)
  have h := zero (fun i => F.padLetter ⟨x,edge (S x).pin node i⟩
    (choice x (edge (S x).pin node i)) (z (edge (S x).pin node i)))
  rwa [terminalChoiceValue_on_carriers] at h

theorem InputData.read_terminal_choice_live (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (choices : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    {m : ℕ} (arity : ∀ x node,Fintype.card ((S x).I node) ≤ m) :
    Tests enc (terminalChoiceLive F choice) := by
  unfold terminalChoiceLive
  apply Book.all h.nodes
  intro Y code r node hr hn
  let up : HeadRequest (S ∘ r) → HeadRequest S := fun w => ⟨r w.1,w.2⟩
  have access : Computes ((wireIndex (S ∘ r)).inspect code)
      (fun w => (wireIndex S).inspect enc (up w)) :=
    (wireIndex S).call (hr.read Sigma.fst (wireIndex (S ∘ r)).origin) (wireIndex (S ∘ r)).element
  let F' : SectorFrames ((wireIndex (fun y => S (r y))).inspect code)
      ((f.pull r).pull Sigma.fst) (fun w => P (up w)) := F.read up access
  have here := InputData.read_terminal_vertex_live (D:=D) (S := fun y => S (r y)) (L := fun y => L (r y))
    (enc := code) (f := f.pull r) (P := fun w => P (up w)) F'
    node (fun y => choice (r y)) (h.read r hr) (extension.read r hr) hn (choices.read r hr) (fun y => arity (r y) (node y))
  apply here.iff
  intro y
  simp only [terminalVertexLive,terminalChoiceVertexValue,terminalPortSectorValue,
    portHead,vertexSector,F',SectorFrames.read,up]
  rfl

end Holant.Channel.Filtration.Data
