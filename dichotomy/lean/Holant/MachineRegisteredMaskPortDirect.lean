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
local notation "item₀" => (fun i : Holant.Oracle.Modular.ports (G x) v => (W).item ⟨v,i⟩)
local notation "blk" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  heads.localBlockEquiv x v i (a i))
local notation "selected₀" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  joint.selectedShape (wh i) (blk a i).val (blk a i).property)


open Holant.Oracle.Transfer
local notation "serial" => (fun i : Holant.Oracle.Modular.ports (G x) v =>
  ((B).rename ⟨v,i⟩).axis.toEmbedding.trans (heads.numberedSlots (wh i)))

omit [∀ x,Fintype (J x)] in
theorem point_name_by_slot
    (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (slot : (item₀ i).L.I) (large : d ^ 2 < p x)
    {s : Shape (Fin d) d} {sh : selected₀ a i = s}
    {R E₁ : Type} [Fintype R] {P : Matrix (MatrixIndex D) (MatrixIndex D) (J x)}
    {S₀ : SlotLift P R} {side : Bool}
    {h₁ : ShapeLetter (heads.geometricShape (wh i) (blk a i)) (serial i slot) = E₁}
    {h₂ : E₁ = R} {h₄ : ShapeLetter s (serial i slot) = R}
    {u : (item₀ i).L.T (a i) slot ≃ E₁} {w : (item₀ i).L.T (a i) slot ≃ R}
    (raw : SlotLift.NamedAt (heads.physicalPortSearchedRouteSlot joint x v a i slot large)
      side ((heads.gaugePortLetter joint x v a i large s sh slot).trans (Equiv.cast h₄))
      (Pauli.Sites.Selection.matrixAlphabet D) (θ x).toRingHom S₀)
    (read : w = u.trans (Equiv.cast h₂))
    (form : u = (heads.portCell x v i (a i) slot).trans
      ((paddedLetter (heads.numberedSlots (wh i)) (heads.geometricSlot_le (wh i) (blk a i))
        (((B).rename ⟨v,i⟩).axis slot)).trans (Equiv.cast h₁))) :
    SlotLift.NamedAt (heads.physicalPortSearchedRouteSlot joint x v a i slot large)
      side w (Pauli.Sites.Selection.matrixAlphabet D) (θ x).toRingHom S₀ :=
  heads.point_name_from_coordinates joint x v a i slot large
    (s := s) (sh := sh) (u := u) (w := w) (h₂ := h₂) (h₄ := h₄)
    raw read form

end Holant.Oracle.Modular.TerminalProjectors
