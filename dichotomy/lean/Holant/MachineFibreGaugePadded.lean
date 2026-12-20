import Holant.MachineFibreGaugeSelected
import Holant.MachineFibreSeedSourceFamily
import Holant.MachineFibreSeedSourceEquation
import Holant.MachineFibreGaugePoint
import Holant.MachineFibreLineAction
import Holant.MachineFibreSeedPaddedOutput
import Holant.ResidueTerminalPortRouteFrames

/-! Line readout in the searched and physical slot coordinates, at one incidence. -/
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


variable (x : X) (v : Fin (G x).vertices)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "wh" => (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v)
local notation "item₀" => (fun i : Holant.Oracle.Modular.ports (G x) v => (W).item ⟨v,i⟩)
local notation "blk" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  heads.localBlockEquiv x v i (a i))
local notation "selected₀" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  joint.selectedShape (wh i) (blk a i).val (blk a i).property)
local notation "serial" => (fun i : Holant.Oracle.Modular.ports (G x) v =>
  ((B).rename ⟨v,i⟩).axis.toEmbedding.trans (heads.numberedSlots (wh i)))


local notation "size₁" => Fintype.card (D × D)

abbrev paddedPortFamily (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (slot : (item₀ i).L.I) (large : d ^ 2 < p x) (small : d < p x)
    (s : Shape (Fin d) d) (k : Fin d)
    (s' : Shape (Fin d) d) (sh' : selected₀ a i = s')
    (e : ShapeLetter s' (serial i slot) = ShapeLetter s k)
    (side : Bool) (same : side = (Many.ends (G x) ⟨v,i⟩).2)
    {u : Matrix (Fin size₁) (ShapeLetter s k × ShapeLetter s k) (Ω x)}
    {r : Matrix (ShapeLetter s k × ShapeLetter s k) (Fin size₁) (Ω x)}
    (read :
      let letter := (heads.gaugePortLetter joint x v a i large s' sh' slot).trans (Equiv.cast e)
      let f := letter.prodCongr letter
      let A₀ := stack (heads.physicalPortSearchedU joint x v a i large)
        (heads.physicalPortSearchedV joint x v a i large) * slotEmbedding (K := Ω x) (A := (item₀ i).L.T (a i)) slot
      let B₀ := slotReadback (K := Ω x) (A := (item₀ i).L.T (a i)) slot *
        stack (heads.physicalPortSearchedV joint x v a i large) (heads.physicalPortSearchedU joint x v a i large)
      u = (if side then B₀ᵀ else A₀).submatrix idx f.symm ∧
      r = (if side then A₀ᵀ else B₀).submatrix f.symm idx) :=
  SlotLift.padded_source_family (heads.physicalPortMaskRouteSlot x v a i slot small)
    (heads.physicalPortSearchedRouteSlot joint x v a i slot large)
    (Many.ends (G x) ⟨v,i⟩).2 side same
    (heads.gaugePortLetter joint x v a i large s' sh' slot)
    idx (Equiv.cast e) u r read (θ x).toRingHom (fun (M₀ : Relay.Label D (J x)) b => lineSide b M₀)

end Holant.Oracle.Modular.TerminalProjectors
