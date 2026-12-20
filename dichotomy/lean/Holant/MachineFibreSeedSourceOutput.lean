import Holant.MachineFibreGaugePadded
import Holant.MachineFibreSeedSourceFamily
import Holant.MachineFibreSeedSourceEquation
import Holant.MachineFibreGaugePoint
import Holant.MachineFibreLineAction
import Holant.MachineFibreSeedSourceGauge
import Holant.MachineFibreSeedPaddedOutput
import Holant.ResidueTerminalPortRouteFrames

/-! The padded detector and the physical mask use identical internal
coordinates after the slot gauge is applied to the physical line. -/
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

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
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


private abbrev seedSearchedRead (small : ∀ x,d < p x) :=
  heads.selectedRouteEnd_point_read joint
      (fun y : Input heads joint t => y.val.val.val.origin)
      (fun y => y.val.val.val.start) (fun y => visitSource y.val.val.val)
      (source_sector_live heads joint t first) (slotShape (D := D) t (axis).1)
      (source_shape_fixed heads joint t first) (axis).2
      (source_slot_fixed heads joint t first) (source_slot_positive heads joint t first)
      (fun y => shape_unit (J y.val.val.val.origin) (small y.val.val.val.origin)
        (slotShape (D := D) t (axis).1) (axis).2) q
      (sourceSlot_local_matrices heads joint t first q a labels large i slot start)

/-- A local physical line passes the numbered test after the same gauge and alphabet extension. -/
abbrev sourceSlot_padded (small : ∀ x,d < p x) :=
  heads.paddedPortFamily joint root v a i slot (large root) (small root)
    (slotShape (D := D) t (axis).1) (axis).2 (slotShape (D := D) t (portIndex heads joint t q i))
    (physical_shape_at_port heads joint t q a labels (large root) i)
    (congrArg (Letter (D := D) t)
      ((physicalAxis_eq_source heads joint t q i slot start).trans (sourceAxis_constant heads joint t q first)))
    (request).start.2 (congrArg Prod.snd start)
    (seedSearchedRead heads joint t first q a labels large i slot start small)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
