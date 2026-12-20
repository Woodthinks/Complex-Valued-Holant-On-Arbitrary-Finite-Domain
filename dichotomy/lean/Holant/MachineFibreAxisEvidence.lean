import Holant.MachineFibreAxisPair
import Holant.ResidueTerminalTraceAt
import Holant.ResidueTerminalPortRouteFrames

/-! A numbered pair with its native slot maps. This witness forgets the padded axis family. -/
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

def AxisReading (key : Key d r₀ (J x)) (v : Fin (G x).vertices) (row : (W).LabelsAt v)
    (a b : (W).Positions v) : Prop :=
  ∃ (s t : ends), s = routeFormalEnd (model := model) x ⟨⟨v,a.1⟩,a.2⟩ ∧
    Data.formalFlip t = routeFormalEnd (model := model) x ⟨⟨v,b.1⟩,b.2⟩ ∧
  ∃ (small : d < p x) (Y : Type) (_ : Fintype Y)
    (l : Y ≃ (W).Row v row a) (r : Y ≃ (W).Row v row b)
    (P Q : Matrix (Fin r₀) (Fin r₀) (Ω x)) (u : SlotLift P Y) (z : SlotLift Q Y)
    (M N : Matrix Y Y (Ω x)),
    P = (Data.routeProjector heads.routeTable num x s key.1).map field₀ ∧
    Q = (Data.routeProjector heads.routeTable num x t key.2.1).map field₀ ∧
    M * N = 1 ∧ N * M = 1 ∧
    (let mask := heads.physicalPortMaskRouteSlot x v row a.1 a.2 small
     let q := ((mask.oriented s.2).retype l).reindex num
     u.U = q.U ∧ u.V = q.V) ∧
    (let mask := heads.physicalPortMaskRouteSlot x v row b.1 b.2 small
     let q := ((mask.oriented t.2).retype r).reindex num
     z.U = q.U ∧ z.V = q.V) ∧
    key.2.2.map field₀ = ClassicalSum.Cycle.Transition.C (u.bridge z M N) (z.bridge u N M) ∧
    (a ∈ (W).retainedAt f v row → b ∈ (W).retainedAt f v row →
      FramedReading ν₀ ((W).ketAt f v row)
        (fun i => (rowFrame (model x).model.placement.slots v row i).val) a b l r M)

private def indexedOne (Y L : Type) [Field L] (e : DecidableEq Y) : Matrix Y Y L :=
  let _ := e
  1

theorem axis_unit {Y L : Type} [Field L] [e : DecidableEq Y] {M : Matrix Y Y L}
    (h : M = (1 : Matrix Y Y L)) :
    M = indexedOne Y L (fun a b => Classical.propDecidable (a = b)) := by
  change M = indexedOne Y L e at h
  rw [Subsingleton.elim e (fun a b => Classical.propDecidable (a = b))] at h
  exact h

end Holant.Oracle.Modular.TerminalProjectors
