import Holant.ResidueTerminalPortJointGauge
import Holant.MachineTerminalPortProductGauge
import Holant.MachineTerminalMaskValues
import Holant.ResidueTerminalPrimal

/-! Independently compare all actual port frames and regroup their slot
changes into a single gauge on the complete physical row. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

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
local notation "m" => (model x)
local notation "n" => (model x).model
local notation "pin" => (Many.ends (G x))

def physicalBaseU (_heads : TerminalProjectors (l := l) model scan θ) (x : X) (v : Fin (G x).vertices) (a : ((model x).model.scan.Selection).LabelsAt v) (i : ports (G x) v) :
    Matrix D (Config ((((model x).model.scan.Selection).item ⟨v,i⟩).L.T (a i))) (Ω x) :=
  inc (Ω x) (PartialGrid.slot (((model x).model.placement.viewed).loc ⟨v,i⟩) (a i))

def physicalBaseV (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v) :
    Matrix (Config (((W).item ⟨v,i⟩).L.T (a i))) D (Ω x) :=
  (heads.physicalBaseU x v a i)ᵀ

omit [(x : X) → Fintype (J x)] in
theorem physical_mask_frame_factors (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v) :
    heads.physicalPortMaskU x v a i = ((m).gauge (edge pin v i)).val * heads.physicalBaseU x v a i ∧
    heads.physicalPortMaskV x v a i = heads.physicalBaseV x v a i * ((m).gauge (edge pin v i)).inv := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  let base := inc (Ω x) (PartialGrid.slot ((n).placement.plan.loc w.2) (heads.tag w j))
  let r := heads.portWords x v i (a i)
  have same (u : D) (t : Config (((W).item ⟨v,i⟩).L.T (a i))) :
      base u (r t) = heads.physicalBaseU x v a i u t := by
    change (if u = (n).placement.plan.loc w.2 ⟨heads.tag w j,r t⟩ then (1 : Ω x) else 0) =
      if u = (B).loc ⟨v,i⟩ ⟨a i,t⟩ then 1 else 0
    rw [heads.portWords_same x v i (a i) t]
  constructor
  · ext u t
    change (∑ y : D,((m).gauge w.2).val u y * base y (r t)) =
      ∑ y : D,((m).gauge w.2).val u y * heads.physicalBaseU x v a i y t
    exact Finset.sum_congr rfl fun y _ => congrArg _ (same y t)
  · ext t u
    change (∑ y : D,base y (r t) * ((m).gauge w.2).inv y u) =
      ∑ y : D,heads.physicalBaseU x v a i y t * ((m).gauge w.2).inv y u
    exact Finset.sum_congr rfl fun y _ => congrArg (fun d₀ => d₀ * ((m).gauge w.2).inv y u) (same y t)

end Holant.Oracle.Modular.TerminalProjectors
