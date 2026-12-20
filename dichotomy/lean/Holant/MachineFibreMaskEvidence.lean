import Holant.MachineFibreMaskVisit
import Holant.MachineFibreAxisEvidence

/-! The stored axis reading supplies a native register visit with the actual booked key. -/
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



private theorem flip_inj {n : ℕ} : Function.Injective (Data.formalFlip (n := n)) := by
  have inv : Function.Involutive (Data.formalFlip (n := n)) := by
    intro e
    simp [Data.formalFlip]
  exact inv.injective

omit [∀ x,Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem mask_visit_of_reading (v : Fin (G x).vertices) (row : (W).LabelsAt v) (same : row₀ v = row)
    (a b : (W).Positions v) (s t : ends) (key : Key d r₀ (J x))
    (hs : s = routeFormalEnd (model := model) x ⟨⟨v,a.1⟩,a.2⟩)
    (ht : Data.formalFlip t = routeFormalEnd (model := model) x ⟨⟨v,b.1⟩,b.2⟩)
    (left : Data.routeProjector heads.routeTable num x s key.1 = P₀ s)
    (right : Data.routeProjector heads.routeTable num x t key.2.1 = P₀ t)
    (transition : entry s t = key.2.2)
    (read : heads.AxisReading x f key v row a b) :
    (B).AxisVisit sheet o hc T₀ ν₀ frame₀ project₀ transfer₀ ⟨((),v),a⟩ ⟨((),v),b⟩ s t := by
  refine read.elim fun s' rem => rem.elim fun t' args => ?_
  have es := args.1.trans hs.symm
  have et := flip_inj (args.2.1.trans ht.symm)
  subst s' t'
  refine args.2.2.elim fun small p₁ => p₁.elim fun Y p₂ => p₂.elim fun fy p₃ =>
    p₃.elim fun l p₄ => p₄.elim fun r p₅ => p₅.elim fun _ p₆ => p₆.elim fun _ p₇ =>
      p₇.elim fun u p₈ => p₈.elim fun z' p₉ => p₉.elim fun M p₁₀ => p₁₀.elim fun N data => ?_
  let _ : Fintype Y := fy
  have units := data.2.2
  have frames := units.2.2
  exact heads.mask_visit x o hc T₀ P₀ entry v row same a b s t small l r u z'
    (data.1.trans (congrArg (fun A => Matrix.map A field₀) left))
    (data.2.1.trans (congrArg (fun A => Matrix.map A field₀) right))
    M N units.1 units.2.1 frames.1 frames.2.1
    ((congrArg (fun A => Matrix.map A field₀) transition).trans frames.2.2.1) frames.2.2.2

end Holant.Oracle.Modular.TerminalProjectors
