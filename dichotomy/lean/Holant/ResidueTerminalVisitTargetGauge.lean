import Holant.MachineFibreGaugePoint
import Holant.MachineFibreGaugeSelected
import Holant.MachineFibreGaugeEnd
import Holant.ResidueTerminalVisitTargetSlot
import Holant.ResidueTerminalVisitRowGauge
import Holant.ResidueTerminalSelectedEndMap

/-! Relate the actual searched source end to the local physical slot
frame using the same incidence word and letter equivalences. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (i : Holant.Oracle.Modular.ports (G ((q.val.val.val).origin)) ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (slot : (((model ((q.val.val.val).origin)).model.scan.Selection).item ⟨((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1),i⟩).L.I)
  (finish : Data.formalFlip (q.val.val.val).finish = routeFormalEnd (model := model) ((q.val.val.val).origin) ⟨⟨((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1),i⟩,slot⟩)

local notation "axis" => (targetAxis heads joint t first)

set_option maxHeartbeats 24000 in
private abbrev targetSectorActual :=
  let j := heads.localBlockEquiv root v i (a i)
  let bind := physicalAxis_eq_target heads joint t q i slot finish
  let named : i = heads.visitTargetPort q.val :=
    (portEquiv heads joint t q).injective (congrArg Prod.fst bind)
  let row : (request).labels i = j.val := (congrFun labels i).symm
  let same : (S root).visitOwner (Data.formalFlip (request).finish) =
      (S root).visitOwner (request).start := q.val.property.1.1.symm
  let label : visitTarget request = (request).labels (heads.visitTargetPort q.val) := by
    simp [visitTarget,Data.visitExitLabel,visitTargetPort,same]
  let ej : visitTarget request = j.val :=
    label.trans ((congrArg (request).labels named.symm).trans row)
  ej

set_option maxHeartbeats 24000 in
private abbrev targetWireActual :=
  let ew : (S root).formalWire (request).finish = (Many.ends (G root) ⟨v,i⟩).1 :=
    (congrArg (S root).formalWire finish).trans (routeFormalEnd_wire (model := model) root ⟨⟨v,i⟩,slot⟩)
  ew

set_option maxHeartbeats 24000 in
private abbrev targetShapeActual :=
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
  let j := heads.localBlockEquiv root v i (a i)
  let bind := physicalAxis_eq_target heads joint t q i slot finish
  let axisEq := bind.trans (targetAxis_constant heads joint t q first)
  let portEq : portIndex heads joint t q i = (axis).1 := congrArg Prod.fst axisEq
  let shapeEq : joint.selectedShape w j.val j.property = slotShape (D := D) t (axis).1 :=
    (physical_shape_at_port heads joint t q a labels (large root) i).trans
      (congrArg (slotShape (D := D) t) portEq)
  shapeEq

set_option maxHeartbeats 550000 in
private abbrev targetSlot_raw_matrices :=
  heads.selectedEnd_cast_port joint root v a i slot (large root)
    (slotShape (D := D) t (axis).1) (targetShapeActual heads joint t first q a labels large i slot finish) (request).finish (visitTarget request)
    (targetWireActual heads joint t q i slot finish) (targetSectorActual heads joint t q a labels i slot finish) (target_sector_live heads joint t first q) (target_shape_fixed heads joint t first q)
    (axis).2 (target_slot_fixed heads joint t first q) (target_slot_positive heads joint t first)
    (shape_unit (J root) ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large root)) (slotShape (D := D) t (axis).1) (axis).2)
    (congrArg Prod.snd ((physicalAxis_eq_target heads joint t q i slot finish).trans (targetAxis_constant heads joint t q first))) (slotShape (D := D) t (portIndex heads joint t q i))
    (physical_shape_at_port heads joint t q a labels (large root) i)
    (congrArg (Letter (D := D) t) ((physicalAxis_eq_target heads joint t q i slot finish).trans (targetAxis_constant heads joint t q first)))

/-- The target slot's searched lift is exactly its local incidence
embedding and readback, transported to the branch letter and side. -/
abbrev targetSlot_local_matrices :=
  heads.selectedRouteEnd_point_read joint
    (fun y : Input heads joint t => y.val.val.val.origin)
    (fun y => y.val.val.val.finish) (fun y => visitTarget y.val.val.val)
    (target_sector_live heads joint t first) (slotShape (D := D) t (axis).1)
    (target_shape_fixed heads joint t first) (axis).2
    (target_slot_fixed heads joint t first) (target_slot_positive heads joint t first)
    (fun y => shape_unit (J y.val.val.val.origin) ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large y.val.val.val.origin))
      (slotShape (D := D) t (axis).1) (axis).2) q
    (targetSlot_raw_matrices heads joint t first q a labels large i slot finish)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
