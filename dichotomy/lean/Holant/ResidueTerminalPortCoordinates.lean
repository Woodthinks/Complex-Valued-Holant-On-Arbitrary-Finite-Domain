import Holant.ResidueTerminalPhysicalJointGauge
import Holant.ResidueTerminalLocalLabels
import Holant.ScalarCoverPointPort

/-! Physical incidences carry independent local sector labels. Their
native grid words are renamed to the same padded joint digits searched
at the corresponding wire head. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical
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

/-- No condition identifies the labels at distinct incidences of the
same wire. -/
def physicalPortDigits (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : ports (G x) v)
    (large : d ^ 2 < p x) :
    Config (((W).item ⟨v,i⟩).L.T (a i)) ≃
      ShapeWord (joint.selectedShape (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i)
        (heads.localBlockEquiv x v i (a i)).val
        (heads.localBlockEquiv x v i (a i)).property) := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  let renamed := heads.portWords x v i (a i)
  let digits := paddedWordEquiv (heads.numberedSlots w) (heads.geometricSlot_le w j)
  let shape := heads.selectedShape_eq_geometric joint w j large
  exact renamed.trans (digits.trans (Equiv.cast (congrArg ShapeWord shape.symm)))

omit [(x : X) → Fintype (J x)] in
theorem physicalPortDigits_at (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (large : d ^ 2 < p x)
    (word : Config (((W).item ⟨v,i⟩).L.T (a i)))
    (slot : ((W).item ⟨v,i⟩).L.I) :
    let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
    let j := heads.localBlockEquiv x v i (a i)
    let h := heads.selectedShape_eq_geometric joint w j large
    let digit := (Equiv.cast (congrArg ShapeWord h)) (heads.physicalPortDigits joint x v a i large word)
    digit (slotNumber (model := model) w (((B).rename ⟨v,i⟩).axis slot)) =
      paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j)
        (((B).rename ⟨v,i⟩).axis slot) (heads.portCell x v i (a i) slot (word slot)) := by
  dsimp only [physicalPortDigits,Equiv.trans_apply]
  simp only [Equiv.cast_apply,cast_cast]
  rw [← heads.portWords_reads]
  exact nativeToPadded_at _ _ _ _

/-- All local slots, including both incidence sets of any self-loop,
are reindexed independently. -/
def physicalRowDigits (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (large : d ^ 2 < p x) :
    Config ((W).Row v a) ≃ ∀ i : ports (G x) v,
      ShapeWord (joint.selectedShape (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i)
        (heads.localBlockEquiv x v i (a i)).val
        (heads.localBlockEquiv x v i (a i)).property) :=
  (Pauli.Slot.Array.group ((W).grids v) a).trans (Equiv.piCongrRight (fun i =>
    heads.physicalPortDigits joint x v a i large))

end Holant.Oracle.Modular.TerminalProjectors
