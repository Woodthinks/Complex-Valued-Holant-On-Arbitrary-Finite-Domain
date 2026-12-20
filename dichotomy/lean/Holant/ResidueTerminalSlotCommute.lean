import Holant.ResidueTerminalSourceSlot
import Holant.ResidueTerminalSlotAlgebra
import Holant.ResidueTerminalPacketJointSlot

/-! Slot algebras in one geometric grid commute before and after
specialization along the common place. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {D A B : Type} [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq D] in
/-- The image of the trace projector consists of local slot actions. -/
theorem project_action (U : Matrix D (A × B) ℂ) (X : Matrix D D ℂ) :
    ∃ M : Matrix A A ℂ, project (space U) X = Slot.action U M := by
  let Y := Uᴴ * X * U
  let M : Matrix A A ℂ := fun a b =>
    (Fintype.card B : ℂ)⁻¹ * ∑ t : B, Y (a,t) (b,t)
  refine ⟨M,?_⟩
  rw [space_standard,project_frame,Slot.action_apply]
  apply congrArg (fun Z => U * Z * Uᴴ)
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [standard_project]
  change (if b = d then M a c else 0) = M a c * (1 : Matrix B B ℂ) b d
  by_cases h : b = d <;> simp [Matrix.one_apply,h]

end Holant.Pauli.Slot.Hilbert

namespace Holant.Oracle.Chart.JointFrame
open Matrix Pauli Channel Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]

omit [DecidableEq D] in
theorem chart_actions_commute (V : Matrix D (Word A) ℂ) (iso : Vᴴ * V = 1)
    (i j : I) (ne : i ≠ j) (M : Matrix (A i) (A i) ℂ)
    (N : Matrix (A j) (A j) ℂ) :
    Commute (Slot.action (Slot.chart V i) M) (Slot.action (Slot.chart V j) N) := by
  rw [action_in_chart,action_in_chart,Slot.Hilbert.axis_eq_joint,Slot.Hilbert.axis_eq_joint]
  unfold Commute SemiconjBy
  simp only [Channel.expand,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V _,iso,Matrix.one_mul,
    ← Matrix.mul_assoc Vᴴ V _,iso,Matrix.one_mul]
  rw [← Matrix.mul_assoc _ _ Vᴴ,← Matrix.mul_assoc (slotMatrix j N) _ Vᴴ,
    (slotMatrix_commute i j ne M N).eq]

theorem chart_projectors_commute (V : Matrix D (Word A) ℂ) (iso : Vᴴ * V = 1)
    (i j : I) (ne : i ≠ j) :
    ∀ a b c d, Commute
      (projectionEntry (Slot.Hilbert.space (Slot.chart V i)) a b)
      (projectionEntry (Slot.Hilbert.space (Slot.chart V j)) c d) := by
  intro a b c d
  obtain ⟨M,hM⟩ := Slot.Hilbert.project_action (Slot.chart V i) (Matrix.single a b 1)
  obtain ⟨N,hN⟩ := Slot.Hilbert.project_action (Slot.chart V j) (Matrix.single c d 1)
  rw [project_single] at hM hN
  rw [hM,hN]
  exact chart_actions_commute V iso i j ne M N

end Holant.Oracle.Chart.JointFrame

namespace Holant.Pauli.Slot.Grid
open Matrix Channel Oracle.Chart.JointFrame
open scoped Classical

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]
  {E : J → Channel.Op D} (L : Grid E)

omit [Fintype J] in
theorem matrixSector_entries_commute (tag : J) (i j : L.I) (ne : i ≠ j) :
    ∀ a b c d, Commute (projectionEntry (L.matrixSector i tag) a b)
      (projectionEntry (L.matrixSector j tag) c d) := by
  exact chart_projectors_commute (L.V tag) (L.iso tag) i j ne

end Holant.Pauli.Slot.Grid

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Oracle.Chart.JointFrame Descent Many.Restart Pauli Pauli.Sites.Scan Pauli.Slot
open Channel.Filtration.ReplayOp
open scoped Classical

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
/-- All local slot witnesses are selected simultaneously in the one
sector chart, so their image algebras retain geometric independence. -/
theorem valued_sector_commuting (j : Cut.Used (heads.P w)) :
    ∃ (P : Matrix D D (Ω w.1))
      (Q : (terminalHead model w).U.L.I → Matrix (D × D) (D × D) (Ω w.1)),
      Along (model w.1).model.place
        (Controlled.conj (terminalFrame model w).source.g
          ((terminalHead model w).U.E (heads.tag w j))) P ∧
      (heads.P w j.val).map (θ w.1).toRingHom = (terminalFrame model w).numeric.push P ∧
      (∀ i, Along (model w.1).model.place
        (Controlled.conj ((terminalFrame model w).source.pair (terminalFrame model w).source.dual).g
          ((terminalHead model w).U.L.matrixSector i (heads.tag w j))) (Q i) ∧
        (heads.guardedSlot w j.val (slotNumber (model := model) w i)).map (θ w.1).toRingHom =
          ((terminalFrame model w).numeric.pair (terminalFrame model w).numeric.dual).push (Q i) ∧
        CornerProjection (Q i) P ∧
        CasimirIdentity (Q i) P (Fintype.card (Slot.rest ((terminalHead model w).U.L.T
          (heads.tag w j)) i))) ∧
      (∀ i k,i ≠ k → ∀ a b c d,
        Commute (projectionEntry (Q i) a b) (projectionEntry (Q k) c d)) := by
  obtain ⟨P,hP,eP,witnesses⟩ := heads.valued_sector w j
  choose Q along eq corner casimir using witnesses
  refine ⟨P,Q,hP,eP,fun i => ⟨along i,eq i,corner i,casimir i⟩,?_⟩
  intro i k ne
  let a := terminalFrame model w
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let iso : a.source.Isometry := rfl
  let Z := grid.inChart a.source iso
  have hi : Z.matrixSector i tag =
      Controlled.conj (a.source.pair a.source.dual).g (grid.matrixSector i tag) :=
    grid.inChart_matrixSector a.source iso (terminalHead model w).U.panel.sectors i tag
  have hk : Z.matrixSector k tag =
      Controlled.conj (a.source.pair a.source.dual).g (grid.matrixSector k tag) :=
    grid.inChart_matrixSector a.source iso (terminalHead model w).U.panel.sectors k tag
  have comm := Z.matrixSector_entries_commute tag i k ne
  rw [hi,hk] at comm
  exact projectionEntries_commute_specialize _ (along i) (along k) comm

end Holant.Oracle.Modular.TerminalProjectors
