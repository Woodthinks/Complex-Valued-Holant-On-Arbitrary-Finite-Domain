import Holant.MachineTerminalSectorEntries
import Holant.MachineTerminalSectorFrames

/-! A physical sector query selects the same head frame for every
occurrence of the wire. The padded letters are used only in the reader. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix Physical
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x, Field (L x)]
  [∀ x, Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S, Fin b → Matrix D D (L w.1)}

omit [Nonempty D] in
theorem InputData.head_sector (h : InputData enc S)
    {q : ∀ x,(S x).C → Fin b}
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q) :
    Tests ((wireIndex S).inspect enc) (fun w : HeadRequest S => q w.1 w.2) := by
  let : Nonempty (Fin b) := ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne b)⟩⟩
  let index := wireIndex S
  have book := h.wires.read Sigma.fst index.origin
  have name := (Book.item book).mp index.element
  exact Book.known (Book.lookup book (sector.read Sigma.fst index.origin) name)

variable (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)

abbrev sectorCoordinate (x : X) (e : (S x).C) (j : Fin b) :=
  SectorCarrier (F.size ⟨x,e⟩ j)

/-- Read a coefficient of the exact terminal sector used in the
contraction proof. The query word is translated through the original input
ports before reading the two numerical frames. -/
theorem InputData.read_terminal_sector_table (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    {q : ∀ x,(S x).C → Fin b}
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    {v : ∀ x,(S x).W} (node : Read enc (fun x => (S x).nodes) v)
    {z : ∀ x i, sectorCoordinate F x (edge (S x).pin (v x) i) (q x (edge (S x).pin (v x) i))}
    (letters : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin (Fintype.card D))))
      (fun x i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩ (q x (edge (S x).pin (v x) i)) (z x i))) :
    f.Val enc (fun x => (S x).terminalSectorTable (algebraMap (S x).K (L x))
      (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (q x) (v x) (z x)) := by
  have ops := extension.field.read Sigma.fst (wireIndex S).origin
  obtain ⟨U,V⟩ := F.read_selected ops (h.head_sector sector)
  let : Nonempty (Fin (Fintype.card D)) := ⟨⟨0,Fintype.card_pos⟩⟩
  refine (h.read_terminal_coefficient extension U V node letters).cong fun x => ?_
  unfold terminalSectorTable compressActive
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (· * algebraMap (S x).K (L x) ((S x).table (v x) t))
  apply Finset.prod_congr rfl
  intro i _
  let w := edge (S x).pin (v x) i
  by_cases side : dual (S x).pin (v x) i = true
  · simp only [incidenceWrite,ite_eq_left side,Matrix.transpose_apply]
    exact F.paddedU_entry ⟨x,w⟩ (q x w) (t i) (z x i)
  · simp only [incidenceWrite,ite_eq_right side]
    exact F.paddedV_entry ⟨x,w⟩ (q x w) (t i) (z x i)

end Holant.Channel.Filtration.Data
