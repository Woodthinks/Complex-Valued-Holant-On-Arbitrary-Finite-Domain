import Holant.ResidueTerminalRouteModels
import Holant.ResidueTerminalAlphabet
import Holant.ClassicalRouteNamedHistory

/-! Every formal route port uses the terminal scan's exact head label
and slot number. The same head numbering is used in both orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors

open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
open Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (p : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "pin" => Many.ends (G x)

def routeBlockNames : BlockNames (model x).model.scan.Selection d := fun s =>
  ((model x).model.placement.viewed.rename s.1).block.toEmbedding.trans (p.blockNumber ⟨x,(pin s.1).1⟩)

def routePhysicalLabel (s : (model x).model.scan.Selection.Formal) (j : Fin (Data.TerminalAlphabet.labels p.P ⟨x,(pin s.1).1⟩).length) : ((model x).model.scan.Selection.item s.1).J :=
  ((model x).model.placement.viewed.rename s.1).block.symm (p.tag ⟨x,(pin s.1).1⟩ ⟨Data.TerminalAlphabet.select p.P _ j,Data.TerminalAlphabet.select_live p.P _ j⟩)

omit [(x : X) → Fintype (J x)] in
theorem routePhysicalLabel_number (s : (model x).model.scan.Selection.Formal) (j : Fin (Data.TerminalAlphabet.labels p.P ⟨x,(pin s.1).1⟩).length) :
    p.routeBlockNames x s (p.routePhysicalLabel x s j) = Data.TerminalAlphabet.select p.P ⟨x,(pin s.1).1⟩ j := by
  unfold routeBlockNames routePhysicalLabel
  change p.blockNumber ⟨x,(pin s.1).1⟩ (((model x).model.placement.viewed.rename s.1).block (((model x).model.placement.viewed.rename s.1).block.symm _)) = _
  exact (congrArg (p.blockNumber ⟨x,(pin s.1).1⟩) (Equiv.apply_symm_apply _ _)).trans (p.blockNumber_tag _ _)

def routeFormalEnd (s : (model x).model.scan.Selection.Formal) : End ((S x).formalSize d) :=
  let head : Data.HeadRequest S := ⟨x,(pin s.1).1⟩
  let slot := ((model x).model.placement.viewed.rename s.1).axis s.2
  (finProdFinEquiv ((S x).wires.order (pin s.1).1,slotNumber (model := model) head slot),(pin s.1).2)

theorem routeFormalEnd_wire (s : (model x).model.scan.Selection.Formal) : (S x).formalWire (routeFormalEnd x s) = (pin s.1).1 := by
  unfold Data.formalWire routeFormalEnd
  rw [Equiv.symm_apply_apply]
  exact (S x).wires.order.symm_apply_apply _

theorem routeFormalEnd_incidence (s : (model x).model.scan.Selection.Formal) : (S x).formalIncidence (routeFormalEnd x s) = s.1 := by
  unfold Data.formalIncidence
  rw [routeFormalEnd_wire]
  exact (pin).symm_apply_apply s.1

theorem routeFormalEnd_slot (s : (model x).model.scan.Selection.Formal) :
    (S x).formalSlot (routeFormalEnd x s) =
      slotNumber (model := model) ⟨x,(pin s.1).1⟩
        (((model x).model.placement.viewed.rename s.1).axis s.2) := by
  unfold Data.formalSlot routeFormalEnd
  rw [Equiv.symm_apply_apply]

theorem routeFormalEnd_side (s : (model x).model.scan.Selection.Formal) :
    (routeFormalEnd x s).2 = (pin s.1).2 := rfl

end Holant.Oracle.Modular.TerminalProjectors
