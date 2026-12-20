import Holant.MachineFibreAxisEvidence

/-! Combining the endpoint equations with the retained pair calculation. -/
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

variable (x : X) (f : Channel.Filtration.Physical.Input ℂ D (ports (G x)))

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed


open Oracle.Transfer Oracle.Tour
local notation "ends" => End ((S x).formalSize d)
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "r₀" => Fintype.card (D × D)
local notation "field₀" => (θ x).toRingHom
local notation "ν₀" => (model x).model.place


local notation "remote" => (fun (s : ends) (k : Fin d) =>
  (Data.routeProjector heads.routeTable num x s k).map field₀)

omit [∀ (x : X), CharP (J x) (p x)] in
omit [∀ x,Fintype (J x)] in
theorem axisReading_of_coordinates (key : Key d r₀ (J x)) (v : Fin (G x).vertices)
    (row : (W).LabelsAt v) (a b : (W).Positions v) (s t : ends)
    (leftEnd : s = routeFormalEnd (model := model) x ⟨⟨v,a.1⟩,a.2⟩)
    (rightEnd : Data.formalFlip t = routeFormalEnd (model := model) x ⟨⟨v,b.1⟩,b.2⟩)
    (small : d < p x) {Y : Type} [Fintype Y] [DecidableEq Y]
    (l : Y ≃ (W).Row v row a) (r : Y ≃ (W).Row v row b)
    {first second : Fin d} {tag : Oracle.Transfer.Box r₀ (J x)}
    (formula : key = (first,second,tag))
    (u : SlotLift (remote s first) Y) (z : SlotLift (remote t second) Y)
    (M₀ N₀ : Matrix Y Y (Ω x))
    (inv : M₀ * N₀ = 1 ∧ N₀ * M₀ = 1)
    (left : let mask := heads.physicalPortMaskRouteSlot x v row a.1 a.2 small
            let q := ((mask.oriented s.2).retype l).reindex num
            u.U = q.U ∧ u.V = q.V)
    (right : let mask := heads.physicalPortMaskRouteSlot x v row b.1 b.2 small
             let q := ((mask.oriented t.2).retype r).reindex num
             z.U = q.U ∧ z.V = q.V)
    (transfer : key.2.2.map field₀ =
      ClassicalSum.Cycle.Transition.C (u.bridge z M₀ N₀) (z.bridge u N₀ M₀))
    (frame : ∀ {c : ℂ},c ≠ 0 → ∀ P : Change.Paired (c • (W).ketAt f v row) a b,
        a ∈ (W).retainedAt f v row → b ∈ (W).retainedAt f v row →
        Channel.Filtration.Link.Reads (ν₀).A.subtype (ν₀).reduce
          (((rowFrame (model x).model.placement.slots v row a).val * P.W *
            (rowFrame (model x).model.placement.slots v row b).valᵀ).submatrix l r) M₀) :
    heads.AxisReading x f key v row a b :=
  ⟨s,t,leftEnd,rightEnd,small,Y,inferInstance,l,r,remote s first,remote t second,
    u,z,M₀,N₀,congrArg (remote s) (congrArg Prod.fst formula).symm,
    congrArg (remote t) (congrArg (fun k => k.2.1) formula).symm,
    axis_unit inv.1,axis_unit inv.2,left,right,transfer,
    fun ha hb _ nz pair => frame nz pair ha hb⟩

end Holant.Oracle.Modular.TerminalProjectors
