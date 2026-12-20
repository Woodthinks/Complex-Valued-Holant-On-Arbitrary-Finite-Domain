import Holant.MachineTerminalJointWordRead
import Holant.MachineTerminalPortSectorRead

/-! Read a joint-word letter at every actual incidence of a vertex.
Each incidence independently selects its wire head and sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Book Oracle.Chart
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x,Field (L x)]
  {f : Oracle.Index L} {b d : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → I → Matrix (D × D) (D × D) (L w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (f.pull Sigma.fst) P Q)
  (v : ∀ x,(S x).W) (sector : ∀ x,(S x).I (v x) → Fin b)

def portHead (x : X) (i : (S x).I (v x)) : HeadRequest S :=
  ⟨x,edge (S x).pin (v x) i⟩

include A in
omit [Nonempty D] in
theorem InputData.port_sectors_live (h : InputData enc S)
    (node : Read enc (fun x => (S x).nodes) v)
    (labels : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) sector) :
    Tests enc (fun x => ∀ i,P (portHead v x i) (sector x i) ≠ 0) := by
  have ports := h.pos id v (.identity _) node
  apply Book.all ports
  intro Y code r i hr hi
  obtain ⟨wire,side⟩ := h.pin r (fun y => v (r y)) i hr (node.read r hr) hi
  let ask (y : Y) : HeadRequest S := portHead v (r y) (i y)
  have access : Computes code (fun y => (wireIndex S).inspect enc (ask y)) :=
    (wireIndex S).call hr (Book.listed (h.wires.read r hr) wire)
  have chosen := Book.lookup (ports.read r hr) (labels.read r hr) hi
  have selected := Book.known chosen
  have all := Known.all fun j : Fin b => (selected.map (· = j)).imp ((A.active j).read ask access)
  exact all.iff fun y => ⟨fun h => h (sector (r y) (i y)) rfl,fun h j eq => eq ▸ h⟩

variable (live : ∀ x i,P (portHead v x i) (sector x i) ≠ 0)
  (word : ∀ x,(S x).I (v x) → Σ t : JointFrame.Shape I d, JointFrame.ShapeWord t)
  (shape : ∀ x i,(A.books (sector x i)).shape ⟨portHead v x i,live x i⟩ = (word x i).1)

def portJointWord (x : X) (i : (S x).I (v x)) : Fin (Fintype.card D) :=
  A.dynamicDigit (fun i : (S x).I (v x) => portHead v x i) (sector x) (live x)
    (word x) (shape x) i

theorem InputData.read_port_joint_word (h : InputData enc S)
    (node : Read enc (fun x => (S x).nodes) v)
    (labels : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) sector)
    (words : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (i : ∀ y,(S (r y)).I (v (r y))), Computes code (fun y => enc (r y)) →
      Read code (fun y => (S (r y)).pos (v (r y))) i → Tests code (fun y => word (r y) (i y))) :
    Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (portJointWord A v sector live word shape) := by
  have ports := h.pos id v (.identity _) node
  apply Book.tabulate ports
  intro Y code r i hr hi
  obtain ⟨wire,side⟩ := h.pin r (fun y => v (r y)) i hr (node.read r hr) hi
  let ask (y : Y) : HeadRequest S := portHead v (r y) (i y)
  have access : Computes code (fun y => (wireIndex S).inspect enc (ask y)) :=
    (wireIndex S).call hr (Book.listed (h.wires.read r hr) wire)
  have chosen := Book.lookup (ports.read r hr) (labels.read r hr) hi
  have selected := Book.known chosen
  exact A.read_dynamicDigit ask (fun y => sector (r y) (i y))
    (fun y => live (r y) (i y)) (fun y => word (r y) (i y))
    (fun y => shape (r y) (i y)) access selected (words r i hr hi)

end Holant.Channel.Filtration.Data

namespace Holant.Oracle.Chart.SectorFrames
open Matrix
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {L : X → Type} [∀ x,Field (L x)]
  {e : Index L} {b : ℕ} {P : ∀ x,Fin b → Matrix D D (L x)}
  (F : SectorFrames enc e P)

theorem paddedU_zero_of_sector_zero (x : X) (j : Fin b) (dead : P x j = 0) :
    F.paddedU x j = 0 := by
  have zero : F.U x j = 0 := by
    calc
      F.U x j = F.U x j * (F.V x j * F.U x j) := by rw [F.inverse,Matrix.mul_one]
      _ = (F.U x j * F.V x j) * F.U x j := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [F.projection,dead,Matrix.zero_mul]
  ext a i
  simp [paddedU,zero]

theorem paddedV_zero_of_sector_zero (x : X) (j : Fin b) (dead : P x j = 0) :
    F.paddedV x j = 0 := by
  have zero : F.V x j = 0 := by
    calc
      F.V x j = (F.V x j * F.U x j) * F.V x j := by rw [F.inverse,Matrix.one_mul]
      _ = F.V x j * (F.U x j * F.V x j) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [F.projection,dead,Matrix.mul_zero]
  ext i a
  simp [paddedV,zero]

end Holant.Oracle.Chart.SectorFrames

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Chart
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x,Field (L x)]
  [∀ x,Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (sector : ∀ x,(S x).I (v x) → Fin b)
  (word : ∀ x,(S x).I (v x) → Fin (Fintype.card D))

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorTable_zero_of_dead (x : X) (i : (S x).I (v x))
    (dead : P (portHead v x i) (sector x i) = 0) :
    terminalPortSectorTable F v sector word x = 0 := by
  unfold terminalPortSectorTable
  apply Finset.sum_eq_zero
  intro t ht
  have zero : (∏ j,if dual (S x).pin (v x) j then
      F.paddedU ⟨x,edge (S x).pin (v x) j⟩ (sector x j) (t j) (word x j)
    else F.paddedV ⟨x,edge (S x).pin (v x) j⟩ (sector x j) (word x j) (t j)) = (0 : L x) := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hu := F.paddedU_zero_of_sector_zero (portHead v x i) (sector x i) dead
    have hv := F.paddedV_zero_of_sector_zero (portHead v x i) (sector x i) dead
    split
    · exact congrFun (congrFun hu (t i)) (word x i)
    · exact congrFun (congrFun hv (word x i)) (t i)
  rw [zero,zero_mul]

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorTable_zero_of_padding (x : X) (i : (S x).I (v x))
    (outside : (F.size (portHead v x i) (sector x i)).val ≤ (word x i).val) :
    terminalPortSectorTable F v sector word x = 0 := by
  unfold terminalPortSectorTable
  apply Finset.sum_eq_zero
  intro t ht
  have zero : (∏ j,if dual (S x).pin (v x) j then
      F.paddedU ⟨x,edge (S x).pin (v x) j⟩ (sector x j) (t j) (word x j)
    else F.paddedV ⟨x,edge (S x).pin (v x) j⟩ (sector x j) (word x j) (t j)) = (0 : L x) := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have notInside : ¬(word x i).val < (F.size (portHead v x i) (sector x i)).val := Nat.not_lt.mpr outside
    unfold portHead at notInside
    split
    · rw [SectorFrames.paddedU,dite_eq_right notInside]
    · rw [SectorFrames.paddedV,dite_eq_right notInside]
  rw [zero,zero_mul]

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorTable_live_coordinates (x : X)
    (live : terminalPortSectorTable F v sector word x ≠ 0) :
    ∀ i,(word x i).val < (F.size (portHead v x i) (sector x i)).val := by
  intro i
  by_contra outside
  exact live (terminalPortSectorTable_zero_of_padding F v sector word x i (Nat.le_of_not_gt outside))

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorTable_live_carriers (x : X)
    (live : terminalPortSectorTable F v sector word x ≠ 0) :
    ∃ a : ∀ i,SectorCarrier (F.size (portHead v x i) (sector x i)),
      ∀ i,F.padLetter (portHead v x i) (sector x i) (a i) = word x i := by
  have inside := terminalPortSectorTable_live_coordinates F v sector word x live
  refine ⟨fun i => (⟨(word x i).val,inside i⟩,()),?_⟩
  intro i
  apply Fin.ext
  rfl

end Holant.Channel.Filtration.Data
