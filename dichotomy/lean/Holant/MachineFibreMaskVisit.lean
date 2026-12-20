import Holant.MachineFibreMaskPlacement
import Holant.MachineFibreAxisLocal

/-! An actual native key supplies the two mask charts and an inverse pair. Its branch-dependent letters disappear before the register test. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open Pauli.Sites.Selection.Plan.Viewed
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed


local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
variable {f : Channel.Filtration.Physical.Input ℂ D (ports (G x))}
  (o : Unit → ∀ v,Occupied (model x).model.scan.Selection f v)
  (hc : ∀ q e, ((model x).model.placement.viewed.branchNetwork f).label e true
      (o q (((model x).model.placement.viewed.branchNetwork f).site e true)) =
    ((model x).model.placement.viewed.branchNetwork f).label e false
      (o q (((model x).model.placement.viewed.branchNetwork f).site e false)))

local notation "pin₀" => ((B).axisPin sheet)
local notation "read₀" => ((B).axisRead sheet o hc)
local notation "maskU₀" => ((B).axisMaskU o (model x).gauge)
local notation "maskV₀" => ((B).axisMaskV o (model x).gauge)
local notation "row₀" => (fun v => (o () v).val)


open Oracle.Transfer Oracle.Tour ClassicalSum.Cycle Pauli.Route
variable (T₀ : ∀ u,CoverBlock (A:=(model x).model.scan.diagonal) (F:=(model x).model.placement.slots) o u)
local notation "ends" => End ((S x).formalSize d)
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "r₀" => Fintype.card (D × D)
local notation "field₀" => (θ x).toRingHom
local notation "ν₀" => (model x).model.place
local notation "frame₀" => (fun e =>
  (⟨maskU₀ e,maskV₀ e⟩ : AxisFrame D ((B).axisCarrier o e) (Ω x)))
variable
  (P₀ : Oracle.Tour.End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) →
    Matrix (Fin (Fintype.card (D × D))) (Fin (Fintype.card (D × D))) (J x))
  (entry : Oracle.Tour.End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) →
    Oracle.Tour.End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) →
      ClassicalSum.Cycle.MapOn (Fin (Fintype.card (D × D))) (J x))
local notation "project₀" => (fun s => ((P₀ s).submatrix (num).symm (num).symm).map field₀)
local notation "transfer₀" => (fun s t => (unnumberTransfer num (entry s t)).map field₀)


set_option maxHeartbeats 80000 in
omit [∀ x, Fintype (J x)] [∀ x, CharP (J x) (p x)] in
theorem mask_visit (v : Fin (G x).vertices) (row : (W).LabelsAt v) (same : row₀ v = row)
    (a b : (W).Positions v) (s t : ends) (small : d < p x)
    {Y : Type} [Fintype Y] (l : Y ≃ (W).Row v row a) (r : Y ≃ (W).Row v row b)
    {P Q : Matrix (Fin r₀) (Fin r₀) (Ω x)} (u : SlotLift P Y) (z : SlotLift Q Y)
    (left : P = (P₀ s).map field₀) (right : Q = (P₀ t).map field₀)
    (M N : Matrix Y Y (Ω x)) (mn : M * N = 1) (nm : N * M = 1)
    (source : let mask := heads.physicalPortMaskRouteSlot x v row a.1 a.2 small
              let q := ((mask.oriented s.2).retype l).reindex num
              u.U = q.U ∧ u.V = q.V)
    (target : let mask := heads.physicalPortMaskRouteSlot x v row b.1 b.2 small
              let q := ((mask.oriented t.2).retype r).reindex num
              z.U = q.U ∧ z.V = q.V)
    (key : (entry s t).map field₀ = ClassicalSum.Cycle.Transition.C
      (u.bridge z M N) (z.bridge u N M))
    (reads : a ∈ (W).retainedAt f v row → b ∈ (W).retainedAt f v row →
      FramedReading ν₀ ((W).ketAt f v row)
        (fun i => (rowFrame (model x).model.placement.slots v row i).val) a b l r M) :
    (B).AxisVisit sheet o hc T₀ ν₀ frame₀ project₀ transfer₀ ⟨((),v),a⟩ ⟨((),v),b⟩ s t := by
  subst row
  subst P
  subst Q
  let sa := heads.physicalPortMaskRouteSlot x v (row₀ v) a.1 a.2 small
  let sb := heads.physicalPortMaskRouteSlot x v (row₀ v) b.1 b.2 small
  let A := frame₀ (pin₀ ⟨((),v),a⟩).1
  let B' := frame₀ (pin₀ ⟨((),v),b⟩).1
  have m := heads.booked_mask_level x o hc v a small
  have n := heads.booked_mask_level x o hc v b small
  have start := A.read_directed u sa num (read₀ ((),v) a) l s.2 m.1 m.2 source.1 source.2
  have finish := B'.read_directed z sb num (read₀ ((),v) b) r t.2 n.1 n.2 target.1 target.2
  have law := AxisFrame.read_law u sa num l s.2
    (heads.physical_mask_law x v (row₀ v) a small) source.1 source.2
  have step := AxisFrame.step_of_key num _ _ u z _ _ start finish law M N mn nm _ key
  exact (B).axisVisit_of_local sheet o hc T₀ ν₀ frame₀ project₀ transfer₀ ((),v)
    a b s t l r M reads step

end Holant.Oracle.Modular.TerminalProjectors
