import Holant.MachineRegisteredMaskAligned
import Holant.MachineRegisteredMaskPortSeed
import Holant.MachineRegisteredMaskPortDirect
import Holant.MachineFibreSeedAxisLetter
import Holant.MachineRegisteredMaskPortInput
import Holant.MachineRegisteredMaskPortEquation
import Holant.ResidueTerminalPortRouteFrames
import Holant.MachineFibreGaugePort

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
local notation "blk" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  heads.localBlockEquiv x v i (a i))
local notation "selected₀" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  joint.selectedShape (wh i) (blk a i).val (blk a i).property)


open Holant.Oracle.Transfer


abbrev name_at_physical
    (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (slot : ((W).item ⟨v,i⟩).L.I) (large : d ^ 2 < p x)
    (s : Shape (Fin d) d) (k : Fin d) (s' : Shape (Fin d) d) (sh' : selected₀ a i = s')
    {u : ((W).item ⟨v,i⟩).L.T (a i) slot ≃ ShapeLetter s' (slotNumber (model := model) (wh i)
      (((B).rename ⟨v,i⟩).axis slot))}
    (same : u = heads.seedPortLetter joint x v a i slot large s' sh')
    (eq : ShapeLetter s' (slotNumber (model := model) (wh i)
      (((B).rename ⟨v,i⟩).axis slot)) = ShapeLetter s k) (side : Bool)
    {P : Matrix (MatrixIndex D) (MatrixIndex D) (J x)}
    {S₀ : SlotLift P (ShapeLetter s k)}
    (raw : SlotLift.NamedAt (heads.physicalPortSearchedRouteSlot joint x v a i slot large)
      side ((heads.gaugePortLetter joint x v a i large s' sh' slot).trans (Equiv.cast eq))
      (Pauli.Sites.Selection.matrixAlphabet D) (θ x).toRingHom S₀) :=
  SlotLift.NamedAt.aligned same
    (heads.name_at_seed joint x v a i slot large s k s' sh' eq side raw)

end Holant.Oracle.Modular.TerminalProjectors
