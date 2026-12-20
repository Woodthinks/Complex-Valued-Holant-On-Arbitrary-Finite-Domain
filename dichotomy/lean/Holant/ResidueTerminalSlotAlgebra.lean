import Holant.ResidueTerminalRouteGuard
import Holant.ResidueTerminalSourceSlot

/-! Each live terminal slot has a specialized corner algebra in the
same valued chart as the sector projection. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Oracle.Chart.JointFrame Descent Many.Restart Pauli Pauli.Sites.Scan Pauli.Slot
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem slot_grid_laws {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]
    {E : J → Channel.Op D} (L : Slot.Grid E) (i : L.I) (j : J) :
    CornerProjection (L.matrixSector i j) (E j) ∧
      CasimirIdentity (L.matrixSector i j) (E j) (Fintype.card (Slot.rest (L.T j) i)) := by
  rw [← L.position_range i j]
  exact ⟨Slot.Hilbert.space_corner (L.position i j) (L.position_iso i j),
    Slot.Hilbert.space_casimir (L.position i j) (L.position_iso i j)⟩

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (w : (Data.HeadRequest (terminalData T G ρ e i₀ z)))

omit [(x : X) → Fintype (J x)] in
/-- The witnesses are shared by all equations for a selected sector
and use the same playback chart as the numerical head matrices. -/
theorem valued_slot (j : Cut.Used (heads.P w)) (i : (terminalHead model w).U.L.I) :
    ∃ (P : Matrix D D (Ω w.1)) (Q : Matrix (D × D) (D × D) (Ω w.1)),
      Along (model w.1).model.place
        (Controlled.conj (terminalFrame model w).source.g
          ((terminalHead model w).U.E (heads.tag w j))) P ∧
      Along (model w.1).model.place
        (Controlled.conj ((terminalFrame model w).source.pair (terminalFrame model w).source.dual).g
          ((terminalHead model w).U.L.matrixSector i (heads.tag w j))) Q ∧
      (heads.P w j.val).map (θ w.1).toRingHom = (terminalFrame model w).numeric.push P ∧
      (heads.guardedSlot w j.val (slotNumber (model := model) w i)).map (θ w.1).toRingHom =
        ((terminalFrame model w).numeric.pair (terminalFrame model w).numeric.dual).push Q ∧
      CornerProjection Q P ∧
      CasimirIdentity Q P (Fintype.card (Slot.rest ((terminalHead model w).U.L.T (heads.tag w j)) i)) := by
  let a := terminalFrame model w
  let ν := (model w.1).model.place
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let iso : a.source.Isometry := rfl
  let Z := grid.inChart a.source iso
  have he : Z.matrixSector i tag =
      Controlled.conj (a.source.pair a.source.dual).g (grid.matrixSector i tag) :=
    grid.inChart_matrixSector a.source iso (terminalHead model w).U.panel.sectors i tag
  obtain ⟨P,hP,eP⟩ := heads.scalar w j
  obtain ⟨Q,hQ,eQ⟩ := heads.matrix w j i
  have law := slot_grid_laws Z i tag
  rw [he] at law
  obtain ⟨complexCorner,complexCasimir⟩ := law
  refine ⟨P,Q,hP,hQ,eP,?_ ,
    ((complexCorner.toUnits.specialize ν hQ hP).toCornerProjection),
    complexCasimir.specialize ν hQ hP⟩
  rw [heads.guardedSlot_at]
  exact eQ

omit [(x : X) → Fintype (J x)] in
theorem valued_sector (j : Cut.Used (heads.P w)) :
    ∃ P : Matrix D D (Ω w.1),
      Along (model w.1).model.place
        (Controlled.conj (terminalFrame model w).source.g
          ((terminalHead model w).U.E (heads.tag w j))) P ∧
      (heads.P w j.val).map (θ w.1).toRingHom = (terminalFrame model w).numeric.push P ∧
      ∀ i : (terminalHead model w).U.L.I,
        ∃ Q : Matrix (D × D) (D × D) (Ω w.1),
          Along (model w.1).model.place
            (Controlled.conj ((terminalFrame model w).source.pair (terminalFrame model w).source.dual).g
              ((terminalHead model w).U.L.matrixSector i (heads.tag w j))) Q ∧
          (heads.guardedSlot w j.val (slotNumber (model := model) w i)).map (θ w.1).toRingHom =
            ((terminalFrame model w).numeric.pair (terminalFrame model w).numeric.dual).push Q ∧
          CornerProjection Q P ∧
          CasimirIdentity Q P (Fintype.card (Slot.rest ((terminalHead model w).U.L.T (heads.tag w j)) i)) := by
  obtain ⟨P,hP,eP⟩ := heads.scalar w j
  refine ⟨P,hP,eP,?_⟩
  intro i
  obtain ⟨P',Q,hP',hQ,eP',eQ,corner,casimir⟩ := heads.valued_slot w j i
  have same : P' = P := Images.same_value hP' hP
  subst P'
  exact ⟨Q,hQ,eQ,corner,casimir⟩

end Holant.Oracle.Modular.TerminalProjectors
