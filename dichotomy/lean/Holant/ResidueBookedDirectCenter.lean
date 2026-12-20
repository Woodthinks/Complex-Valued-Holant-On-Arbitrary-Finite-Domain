import Holant.ResidueRegisteredGridCopy
import Holant.ResidueBookedDirectLines
import Holant.ResidueTerminalGeometryShape

/-! At a fixed head, it suffices to recover a single positive central
operator over all sector labels. A marked sector has its whole packet
span. A scalar sector needs no auxiliary Pauli basis. -/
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

open Pauli.UniformCenter

variable (x : X)

def SectorCenters (k : (S x).C × Fin d) : Prop :=
  let w := (⟨x,k.1⟩ : Data.HeadRequest S)
  let P := (model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)
  let U := (terminalHead model w).U
  ∀ slot : U.L.I,slotNumber (model := model) w slot = k.2 →
    ∃ M : BlockLetter heads.P x k → Channel.Op ((D × D) × (D × D)),
      (∀ i,(M i).PosSemidef) ∧
      (P.pair (Pauli.Physical.matrices (Pauli.Physical.matrices P))).Allows
        (model x).model.restart.pool (Channel.Register.control (U.E ∘ heads.selectedTag w) M) ∧
      ∀ i,let active := heads.PointMarked w k.2 (Data.TerminalAlphabet.select heads.P w i)
          (active → M i = ∑ t,Channel.outer (heads.sectorLine x k i t)) ∧
          (¬active → ∃ c : ℂ,c ≠ 0 ∧ M i = c • Channel.outer (U.L.matrixSector slot (heads.selectedTag w i)))

omit [(x : X) → Fintype (J x)] in
theorem sector_guarded_packet (k : (S x).C × Fin d) (i : BlockLetter heads.P x k)
    (slot : (terminalHead model ⟨x,k.1⟩).U.L.I)
    (number : slotNumber (model := model) ⟨x,k.1⟩ slot = k.2)
    (h : heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)) :
    Produces ((terminalHead model ⟨x,k.1⟩).U.L.matrixSector slot (heads.selectedTag ⟨x,k.1⟩ i))
      (heads.sectorLine x k i) (∑ t,Channel.outer (heads.sectorLine x k i t)) := by
  let w : Data.HeadRequest S := ⟨x,k.1⟩
  let U := (terminalHead model w).U
  let j := Data.TerminalAlphabet.select heads.P w i
  let a := heads.selectedTag w i
  have eq : slot = h.choose_spec.choose :=
    (heads.numberedSlots w).injective (number.trans h.choose_spec.choose_spec.1.symm)
  subst slot
  let τ := (heads.pointBasis x k.1 k.2 j h).T
  let r := finCongr (heads.pointCount_marked x k.1 k.2 j h)
  have same := heads.sectorLine_marked x k i h
  dsimp only at same
  rw [same]
  let V := U.L.position h.choose_spec.choose a
  have transfer := r.sum_comp (fun t => Channel.outer (Slot.Hilbert.packetLine V τ t))
  refine Eq.mp ?_ (Produces.packet V (U.L.position_iso h.choose_spec.choose a) τ r)
  exact congrArg (Produces (Slot.Hilbert.space V) (Slot.Hilbert.packetLine V τ ∘ r)) transfer.symm

omit [(x : X) → Fintype (J x)] in
theorem sector_guarded_singleton (k : (S x).C × Fin d) (i : BlockLetter heads.P x k)
    (slot : (terminalHead model ⟨x,k.1⟩).U.L.I)
    (h : ¬heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i))
    (c : ℂ) (live : c ≠ 0) :
    let R := (terminalHead model ⟨x,k.1⟩).U.L.matrixSector slot (heads.selectedTag ⟨x,k.1⟩ i)
    Produces R (heads.sectorLine x k i) (c • Channel.outer R) := by
  let w : Data.HeadRequest S := ⟨x,k.1⟩
  let U := (terminalHead model w).U
  let a := heads.selectedTag w i
  let V := U.L.position slot a
  have same : heads.sectorLine x k i = fun _ => Slot.Hilbert.identityLine V := by
    funext t
    simp only [sectorLine,directLine,dite_eq_right h]
    unfold Slot.Hilbert.identityLine
    rw [show V * Vᴴ = U.E a from U.L.position_range slot a]
    rfl
  have size : Fintype.card (heads.sectorLetters x k i) = Fintype.card Unit := by
    exact (Fintype.card_fin _).trans ((heads.pointCount_unmarked _ _ _ _ h).trans
      Fintype.card_unit.symm)
  let r : heads.sectorLetters x k i ≃ Unit := Fintype.equivOfCardEq size
  rw [same]
  exact Produces.singleton V (U.L.position_iso slot a) r c live

omit [(x : X) → Fintype (J x)] in
theorem controls_of_sector_centers (k : (S x).C × Fin d)
    (centers : heads.SectorCenters x k)
    (existsMark : ∃ i : BlockLetter heads.P x k,
      heads.PointMarked ⟨x,k.1⟩ k.2 (Data.TerminalAlphabet.select heads.P ⟨x,k.1⟩ i)) :
    heads.SectorControls x k := by
  obtain ⟨i₀,h⟩ := existsMark
  let w : Data.HeadRequest S := ⟨x,k.1⟩
  let U := (terminalHead model w).U
  let P := (model x).model.restart.sites.position (headAt (Many.ends (G x)) k.1)
  let slot := h.choose_spec.choose
  have number : slotNumber (model := model) w slot = k.2 := h.choose_spec.choose_spec.1
  obtain ⟨M,positive,gate,shape⟩ := centers slot number
  have base : Display.Code (model x).model.restart.pool P U.E := ⟨U.panel.sectors,U.panel.gate⟩
  refine U.L.resolved_control (model x).model.restart.valid base slot (U.gates {slot})
    (heads.selectedTag w) i₀ (heads.sectorLine x k) (heads.sectorLine_sectors x k) M positive gate ?_
  intro i
  by_cases active : heads.PointMarked w k.2 (Data.TerminalAlphabet.select heads.P w i)
  · rw [(shape i).1 active]
    exact heads.sector_guarded_packet x k i slot number active
  · obtain ⟨c,live,eq⟩ := (shape i).2 active
    rw [eq]
    exact heads.sector_guarded_singleton x k i slot active c live

omit [(x : X) → Fintype (J x)] in
theorem directCodes_of_centers (h : ∀ k,heads.SectorCenters x k) : heads.DirectCodes x :=
  heads.directCodes_of_controls x (fun k => heads.controls_of_sector_centers x k (h k))

end Holant.Oracle.Modular.TerminalProjectors
