import Holant.ResiduePhaseExpansion
import Holant.ResidueTerminalPortRouteFrames
import Holant.MachineRegisteredSeedGauge

/-! A conclusion using one active slot and the same pair of gauges as the product expansion. -/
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


local notation "primal" => (fun (a : (W).LabelsAt v) (w : Pauli.Change.Config ((W).Row v a)) =>
  Descent.reduce (model x).model.place (model x).model.actualPrimal v ((B).word v a w))

omit [∀ x,Fintype (J x)] in
theorem gauge_extract (a : (W).LabelsAt v) (i : (W).Positions v)
    (large : d ^ 2 < p x) (small : d < p x)
    {L₀ : Type} [Fintype L₀] [DecidableEq L₀] {A : L₀ → Type}
    [∀ k,Fintype (A k)] [∀ k,DecidableEq (A k)] [∀ k,Nonempty (A k)]
    (number : (W).Positions v ↪ L₀) (letter : ∀ u,(W).Row v a u ≃ A (number u))
    (word : Pauli.Change.Config ((W).Row v a) ≃ (∀ k,A k)) (output : (∀ k,A k) → Ω x)
    (phys : (W).Positions v → Prop) (valid : L₀ → Prop)
    (coords : ∀ z u,word z (number u) = letter u (z u))
    (padding : ∀ k,(∀ u,number u ≠ k) → Subsingleton (A k))
    (matchFree : ∀ u,phys u ↔ valid (number u))
    (expand : heads.PortExpansion joint x v a large number letter word output)
    {Result : Matrix (A (number i)) (A (number i)) (Ω x) →
      Matrix (A (number i)) (A (number i)) (Ω x) → Prop}
    (read :
      let searched := heads.physicalPortSearchedRouteSlot joint x v a i.1 i.2 large
      let mask := heads.physicalPortMaskRouteSlot x v a i.1 i.2 small
      let side := (Many.ends (G x) ⟨v,i.1⟩).2
      ∀ X₁ Z : Matrix ((W).Row v a i) ((W).Row v a i) (Ω x),
        X₁ * Z = 1 → Z * X₁ = 1 →
        searched.U = mask.U * stack Z X₁ → searched.V = stack X₁ Z * mask.V →
        ∀ U V : Matrix (A (number i)) (A (number i)) (Ω x),
          U = (if side then Zᵀ else X₁).submatrix (letter i).symm (letter i).symm →
          V = (if side then X₁ᵀ else Z).submatrix (letter i).symm (letter i).symm →
          Result U V) :
    ∃ (U V : ∀ k,Matrix (A k) (A k) (Ω x)),
      ∃ _g : Seed.Gauge (primal a) output phys valid number letter word U V,Result (U (number i)) (V (number i)) := by
  obtain ⟨c,U,V,hc,inv,shifted,localc,F₀,Z,_,az,za,_,_,slot,hu,hv⟩ := expand
  exact ⟨U,V,⟨coords,padding,matchFree,inv,c,hc,shifted⟩,
    read (F₀ i.1 i.2) (Z i.1 i.2) (az i.1 i.2) (za i.1 i.2)
      (slot i.1 i.2).1 (slot i.1 i.2).2 (U (number i)) (V (number i)) (hu i.1 i.2) (hv i.1 i.2)⟩

end Holant.Oracle.Modular.TerminalProjectors
