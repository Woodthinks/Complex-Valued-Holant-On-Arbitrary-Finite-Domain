import Holant.ClassicalRoutePhysicalMenu
import Holant.MachineRouteSlotOrientation
import Holant.MachineRouteSlotRetype
import Holant.ResidueTerminalRouteGuard

/-! Read a real route endpoint's SlotLift from the same searched joint
frame, the selected sector and the actual wire orientation. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Many.Restart Pauli Pauli.Sites.Scan
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

open Oracle.Transfer Oracle.Tour Oracle.Book

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  {Y : Type} {code : Y → Word} (root : Y → X) (finish : ∀ y,Oracle.Tour.End (((terminalData T G ρ e i₀ z) (root y)).formalSize (Fintype.card D)))
  (sector : Y → Fin (Fintype.card D)) (live : ∀ y,heads.P ⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩ (sector y) ≠ 0)
  (s : JointFrame.Shape (Fin (Fintype.card D)) (Fintype.card D))
  (shape : ∀ y,(joint.books (sector y)).shape
      ⟨⟨root y,((terminalData T G ρ e i₀ z) (root y)).formalWire (finish y)⟩,live y⟩ = s)
  (slot : Fin (Fintype.card D)) (same : ∀ y,((terminalData T G ρ e i₀ z) (root y)).formalSlot (finish y) = slot)
  (positive : 0 < (s slot).val)
  (unit : ∀ y,(Fintype.card (Oracle.Chart.JointFrame.Rest (JointFrame.ShapeLetter s) slot) : J (root y)) ≠ 0)

local notation "head" => (fun y : Y => (⟨root y,(S (root y)).formalWire (finish y)⟩ : Data.HeadRequest S))
local notation "idx" => (Pauli.Sites.Selection.matrixAlphabet D)

def selectedRouteEnd (y : Y) : SlotLift
    (Data.routeProjector heads.routeTable idx (root y) (finish y) (sector y))
      (JointFrame.ShapeLetter s slot) := by
  let native := joint.selectedRouteSlot head sector live s shape slot positive unit y
  let directed := native.oriented (finish y).2
  let indexed := directed.reindex idx
  have equal : (Oracle.Chart.oriented (finish y).2 (heads.guardedSlot (head y) (sector y) slot)).submatrix idx idx =
      Data.routeProjector heads.routeTable idx (root y) (finish y) (sector y) := by
    simp [Data.routeProjector,Data.formalSlotProjector,routeTable,same y]
  exact ⟨indexed.U,indexed.V,indexed.project.trans equal,indexed.inverse⟩

omit [(x : X) → Fintype (J x)] in
theorem selected_route_end_read (origin : Computes code (fun y => enc (root y)))
    (headRead : Computes code (fun y => (Data.wireIndex S).inspect enc (head y)))
    (sectorRead : Tests code sector) (sideRead : Tests code (fun y => (finish y).2))
    (ops : l.RingOps false (fun _ => True) enc) :
    MatRead code (l.pull root) (fun y => (heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y).U) ∧
      MatRead code (l.pull root) (fun y => (heads.selectedRouteEnd joint root finish sector live s shape slot same positive unit y).V) := by
  have localOps := ops.read root origin
  have native := joint.selectedRouteSlot_read head sector live s shape headRead sectorRead localOps slot positive unit
  have directed := SlotLift.oriented_read (joint.selectedRouteSlot head sector live s shape slot positive unit)
    (fun y => (finish y).2) sideRead native.1 native.2
  constructor
  · intro a b
    exact (directed.1 (idx a) b).cong (fun _ => rfl)
  · intro a b
    exact (directed.2 a (idx b)).cong (fun _ => rfl)

end Holant.Oracle.Modular.TerminalProjectors
