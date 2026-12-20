import Holant.MachineFibreGaugePoint
import Holant.MachineFibreGaugeSelected
import Holant.MachineFibreGaugeEnd
import Holant.ResidueTerminalVisitSourceSlot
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
  (start : (q.val.val.val).start = routeFormalEnd (model := model) ((q.val.val.val).origin) ⟨⟨((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1),i⟩,slot⟩)

local notation "axis" => (sourceAxis heads joint t first)

set_option maxHeartbeats 24000 in
private abbrev sourceSectorActual :=
  let j := heads.localBlockEquiv root v i (a i)
  let bind := physicalAxis_eq_source heads joint t q i slot start
  let named : i = heads.visitSourcePort q.val :=
    (portEquiv heads joint t q).injective (congrArg Prod.fst bind)
  let row : (request).labels i = j.val := (congrFun labels i).symm
  let ej : visitSource request = j.val :=
    (congrArg (request).labels named.symm).trans row
  ej

set_option maxHeartbeats 24000 in
private abbrev sourceWireActual :=
  let ew : (S root).formalWire (request).start = (Many.ends (G root) ⟨v,i⟩).1 :=
    (congrArg (S root).formalWire start).trans (routeFormalEnd_wire (model := model) root ⟨⟨v,i⟩,slot⟩)
  ew

set_option maxHeartbeats 24000 in
private abbrev sourceShapeActual :=
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
  let j := heads.localBlockEquiv root v i (a i)
  let bind := physicalAxis_eq_source heads joint t q i slot start
  let axisEq := bind.trans (sourceAxis_constant heads joint t q first)
  let portEq : portIndex heads joint t q i = (axis).1 := congrArg Prod.fst axisEq
  let shapeEq : joint.selectedShape w j.val j.property = slotShape (D := D) t (axis).1 :=
    (physical_shape_at_port heads joint t q a labels (large root) i).trans
      (congrArg (slotShape (D := D) t) portEq)
  shapeEq

set_option maxHeartbeats 550000 in
private abbrev sourceSlot_raw_matrices :=
  heads.selectedEnd_cast_port joint root v a i slot (large root)
    (slotShape (D := D) t (axis).1) (sourceShapeActual heads joint t first q a labels large i slot start) (request).start (visitSource request)
    (sourceWireActual heads joint t q i slot start) (sourceSectorActual heads joint t q a labels i slot start) (source_sector_live heads joint t first q) (source_shape_fixed heads joint t first q)
    (axis).2 (source_slot_fixed heads joint t first q) (source_slot_positive heads joint t first)
    (shape_unit (J root) ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large root)) (slotShape (D := D) t (axis).1) (axis).2)
    (congrArg Prod.snd ((physicalAxis_eq_source heads joint t q i slot start).trans (sourceAxis_constant heads joint t q first))) (slotShape (D := D) t (portIndex heads joint t q i))
    (physical_shape_at_port heads joint t q a labels (large root) i)
    (congrArg (Letter (D := D) t) ((physicalAxis_eq_source heads joint t q i slot start).trans (sourceAxis_constant heads joint t q first)))

/-- The source slot's searched lift is exactly its local incidence
embedding and readback, transported to the branch letter and side. -/
abbrev sourceSlot_local_matrices :=
  heads.selectedRouteEnd_point_read joint
    (fun y : Input heads joint t => y.val.val.val.origin)
    (fun y => y.val.val.val.start) (fun y => visitSource y.val.val.val)
    (source_sector_live heads joint t first) (slotShape (D := D) t (axis).1)
    (source_shape_fixed heads joint t first) (axis).2
    (source_slot_fixed heads joint t first) (source_slot_positive heads joint t first)
    (fun y => shape_unit (J y.val.val.val.origin) ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (large y.val.val.val.origin))
      (slotShape (D := D) t (axis).1) (axis).2) q
    (sourceSlot_raw_matrices heads joint t first q a labels large i slot start)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
