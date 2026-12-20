import Holant.ResidueTerminalGeometryShape
import Holant.ResidueTerminalSlotCommute
import Holant.MachineTerminalNumberedFrame

/-! The actual guarded terminal projectors admit one common tensor
frame over the algebraic closure of the residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Descent Many.Restart Pauli Pauli.Sites.Scan Pauli.Slot
open Channel.Filtration.ReplayOp
open scoped Classical Kronecker

private theorem along_grid_rank {D J Ω : Type} [Fintype D] [DecidableEq D] [Fintype J]
    [Field Ω] {p : ℕ} [CharP Ω p] {ν : Place Ω} {E : J → Channel.Op D}
    (L : Slot.Grid E) (i : L.I) (j : J) {Q : Matrix (D × D) (D × D) Ω}
    (read : Along ν (L.matrixSector i j) Q) (bound : Fintype.card (D × D) < p) :
    Q.rank = Fintype.card (L.T j i) ^ 2 := by
  have idem : L.matrixSector i j * L.matrixSector i j = L.matrixSector i j := by
    change Slot.Hilbert.space (L.position i j) * Slot.Hilbert.space (L.position i j) = _
    exact Slot.Hilbert.projection (L.position_iso i j)
  rw [read.rank_eq idem bound]
  exact Slot.Hilbert.space_rank (L.position i j) (L.position_iso i j)

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [∀ (x : X), IsAlgClosed (Ω x)] [(x : X) → Fintype (J x)] in
theorem geometricShape_rest (w : Head) (j : Cut.Used (heads.P w))
    (large : d < p w.1) (i : (terminalHead model w).U.L.I) :
    Fintype.card (Rest (ShapeLetter (heads.geometricShape w j)) (slotNumber (model := model) w i)) =
      Fintype.card (Slot.rest ((terminalHead model w).U.L.T (heads.tag w j)) i) := by
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let s := heads.geometricShape w j
  let k := slotNumber (model := model) w i
  have shapeSplit : Fintype.card (ShapeWord s) =
      Fintype.card (ShapeLetter s k) * Fintype.card (Rest (ShapeLetter s) k) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr (Equiv.piSplitAt k (ShapeLetter s))
  have gridSplit : Fintype.card (Pauli.Change.Config (grid.T tag)) =
      Fintype.card (grid.T tag i) * Fintype.card (Slot.rest (grid.T tag) i) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr (Slot.separate (grid.T tag) i)
  have same : Fintype.card (ShapeWord s) = Fintype.card (Pauli.Change.Config (grid.T tag)) := by
    rw [heads.geometricShape_sector_rank w j large,heads.sector_rank_product w j large]
    simp [Pauli.Change.Config,Fintype.card_pi,tag,grid]
  have letter : Fintype.card (ShapeLetter s k) = Fintype.card (grid.T tag i) := by
    simp only [ShapeLetter,Fintype.card_fin]
    rw [heads.geometricShape_at w j i,max_eq_right Fintype.card_pos]
  rw [shapeSplit,letter,gridSplit] at same
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos same

omit [(x : X) → Fintype (J x)] in
theorem supported (w : Head) (j : Cut.Used (heads.P w))
    (large : d ^ 2 < p w.1) :
    Supported d (Ω w.1) ((heads.P w j.val).map (θ w.1).toRingHom)
      (fun i => (heads.guardedSlot w j.val i).map (θ w.1).toRingHom)
      (heads.geometricShape w j) := by
  let frame := terminalFrame model w
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let ν := (model w.1).model.place
  let num := heads.numberedSlots w
  let size := heads.geometricSize w j
  have largeD : d < p w.1 := by
    have pos : 0 < d := Fintype.card_pos
    nlinarith
  obtain ⟨P,Q,alongP,eqP,each,independent⟩ := heads.valued_sector_commuting w j
  have complexIdem :
      Controlled.conj frame.source.g ((terminalHead model w).U.E tag) *
          Controlled.conj frame.source.g ((terminalHead model w).U.E tag) =
        Controlled.conj frame.source.g ((terminalHead model w).U.E tag) := by
    rw [← Controlled.conj_mul,(terminalHead model w).U.panel.sectors.idem]
  have idem : P * P = P := Images.same_value (complexIdem ▸ alongP.mul alongP) alongP
  have pRank : P.rank = ((heads.P w j.val).map (θ w.1).toRingHom).rank := by
    rw [eqP,frame.numeric.push_rank]
  have full : Fintype.card (ShapeWord (paddedShape num size)) = P.rank := by
    rw [pRank]
    exact heads.geometricShape_sector_rank w j largeD
  have positive : 0 < P.rank := by
    rw [pRank,heads.sector_rank_product w j largeD]
    exact Finset.prod_pos fun i _ => Fintype.card_pos
  have live : P ≠ 0 := by
    intro h
    rw [h,Matrix.rank_zero] at positive
    exact (Nat.lt_irrefl 0) positive
  have slotRank (i : grid.I) : (Q i).rank = (size i).val ^ 2 := by
    let iso : frame.source.Isometry := rfl
    let Z := grid.inChart frame.source iso
    have eq : Z.matrixSector i tag =
        Controlled.conj (frame.source.pair frame.source.dual).g (grid.matrixSector i tag) :=
      grid.inChart_matrixSector frame.source iso (terminalHead model w).U.panel.sectors i tag
    have h := (each i).1
    rw [← eq] at h
    exact along_grid_rank Z i tag h (by simpa only [Fintype.card_prod,pow_two] using large)
  have joint : Supported d (Ω w.1) P (numberedProjector num Q) (paddedShape num size) := by
    apply supported_of_numbered num size (fun _ => Fintype.card_pos) P Q idem live large full
    · exact fun i => (each i).2.2.1
    · intro i
      change CasimirIdentity (Q i) P (Fintype.card (Rest (ShapeLetter (heads.geometricShape w j)) (slotNumber (model := model) w i)))
      rw [heads.geometricShape_rest w j largeD i]
      exact (each i).2.2.2
    · exact slotRank
    · exact independent
  have gauged := joint.conjugate frame.numeric.u frame.numeric.v frame.numeric.uv frame.numeric.vu
  have projectorEq (i : Fin d) :
      (heads.guardedSlot w j.val i).map (θ w.1).toRingHom =
        stack frame.numeric.u frame.numeric.v * numberedProjector num Q i *
          stack frame.numeric.v frame.numeric.u := by
    by_cases h : ∃ k : grid.I,num k = i
    · obtain ⟨k,rfl⟩ := h
      rw [numberedProjector_at]
      exact (each k).2.1
    · have missing : ∀ k : grid.I,slotNumber (model := model) w k ≠ i := fun k he => h ⟨k,he⟩
      rw [heads.guardedSlot_absent w j.val i missing,numberedProjector_absent num Q i missing]
      simp
  rw [eqP]
  change Supported d (Ω w.1) (frame.numeric.u * P * frame.numeric.v) _ _
  simp only [← projectorEq] at gauged
  exact gauged

end Holant.Oracle.Modular.TerminalProjectors
