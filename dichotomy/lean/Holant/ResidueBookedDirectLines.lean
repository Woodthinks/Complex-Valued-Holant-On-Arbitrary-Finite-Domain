import Holant.ResidueBookedDirectControl
import Holant.ResidueBookedDirectFibre

/-! Direct lines in a sector always form a family of orthogonal
projections. Only their simultaneous physical copy is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical ComplexOrder MatrixOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

abbrev sectorLetters (x : X) (k : (S x).C × Fin d) (i : BlockLetter heads.P x k) :=
  Fin (heads.pointCount x k.1 k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i))

def sectorLine (x : X) (k : (S x).C × Fin d) (i : BlockLetter heads.P x k)
    (r : heads.sectorLetters x k i) := heads.directLine x k ⟨i,r⟩

omit [∀ x,Fintype (J x)] in
theorem sectorLine_marked (x : X) (k : (S x).C × Fin d) (i : BlockLetter heads.P x k)
    (h : heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)) :
    let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i
    let T := (heads.pointBasis x k.1 k.2 j h).T
    let U := (terminalHead model ⟨x,k.1⟩).U
    heads.sectorLine x k i = Slot.Hilbert.packetLine
      (U.L.position h.choose_spec.choose (heads.selectedTag ⟨x,k.1⟩ i)) T ∘
        finCongr (heads.pointCount_marked x k.1 k.2 j h) := by
  funext r
  simp only [sectorLine,directLine,dite_eq_left h]
  rfl

omit [∀ x,Fintype (J x)] in
theorem sectorLine_sectors (x : X) (k : (S x).C × Fin d) (i : BlockLetter heads.P x k) :
    Conditional.Sectors (heads.sectorLine x k i) := by
  let j := Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i
  let a := heads.selectedTag ⟨x,k.1⟩ i
  let U := (terminalHead model ⟨x,k.1⟩).U
  by_cases h : heads.PointMarked ⟨x,k.1⟩ k.2 j
  · let slot := h.choose_spec.choose
    let T := (heads.pointBasis x k.1 k.2 j h).T
    let e := finCongr (heads.pointCount_marked x k.1 k.2 j h)
    have same := heads.sectorLine_marked x k i h
    dsimp only at same
    rw [same]
    exact (Slot.Hilbert.packetLine_sectors _ T (U.L.position_iso slot a)).rename e
  · have one : heads.pointCount x k.1 k.2 j = 1 := heads.pointCount_unmarked x k.1 k.2 j h
    have same : heads.sectorLine x k i = fun _ => Display.Code.matrixIdentity (E := U.E) a := by
      funext r
      simp only [sectorLine,directLine]
      rw [dite_eq_right h]
    have base : Display.Code (model x).model.restart.pool
        ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)) U.E :=
      ⟨U.panel.sectors,U.panel.gate⟩
    have c := (base.matrixIdentity_code (model x).model.restart.valid).sectors
    rw [same]
    exact ⟨fun _ => c.adj a,fun _ => c.idem a,fun r s ne =>
      (ne ((finCongr one).injective (Subsingleton.elim _ _))).elim,fun _ => c.live a⟩

def SectorControls (x : X) (k : (S x).C × Fin d) : Prop :=
  let P := (model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)
  let Q := Pauli.Physical.matrices P
  (P.pair (Q.pair Q)).Allows (model x).model.restart.pool
    (Channel.Register.control ((terminalHead model ⟨x,k.1⟩).U.E ∘ heads.selectedTag ⟨x,k.1⟩)
      (fun i => Channel.Register.control (heads.sectorLine x k i) (heads.sectorLine x k i)))

omit [(x : X) → Fintype (J x)] in
theorem directCode_of_controls (x : X) (k : (S x).C × Fin d) (h : heads.SectorControls x k) :
    Display.Code (model x).model.restart.pool
      (Pauli.Physical.matrices ((model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)))
      (heads.directLine x k) :=
  Display.Code.of_controlled_lines (heads.sectorLine x k) (model x).model.restart.valid
    ((heads.physicalCatalog x).code k.1) (heads.sectorLine_sectors x k)
    (fun i j => heads.directLine_marginal x k ⟨i,j⟩) h

omit [(x : X) → Fintype (J x)] in
theorem directCodes_of_controls (x : X)
    (h : ∀ k : (S x).C × Fin d,(∃ i : BlockLetter heads.P x k,
      heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)) →
      heads.SectorControls x k) : heads.DirectCodes x := by
  intro k
  by_cases hit : ∃ i : BlockLetter heads.P x k,
      heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)
  · exact heads.directCode_of_controls x k (h k hit)
  · exact heads.directCode_unmarked x k (fun i hi => hit ⟨i,hi⟩)

end Holant.Oracle.Modular.TerminalProjectors
