import Holant.ResidueTerminalGeometryShape
import Holant.MachineTerminalJointWordRead

/-! The searched joint book has the same numbered shape as the actual
terminal grid, for every nonzero sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.JointFrame
  Many.Restart Pauli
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
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (A : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

omit [(x : X) → Fintype (J x)] in
theorem selectedShape_eq_geometric (w : Head) (j : Cut.Used (heads.P w))
    (large : d ^ 2 < p w.1) :
    A.selectedShape w j.val j.property = heads.geometricShape w j := by
  have bound : d < p w.1 := by
    have pos : 0 < d := Fintype.card_pos
    nlinarith
  let state : Book.Active (fun w => heads.P w j.val) := ⟨w,j.property⟩
  let shape := (A.books j.val).shape state
  have rank (i : Fin d) : (heads.guardedSlot w j.val i).rank = (shape i).val ^ 2 :=
    ((A.books j.val).fit state).slot_rank i (shape_unit (J w.1) bound shape i)
  funext i
  apply Fin.ext
  change (shape i).val = _
  by_cases found : ∃ k : (terminalHead model w).U.L.I,slotNumber (model := model) w k = i
  · obtain ⟨k,rfl⟩ := found
    have physical := Oracle.Chart.Transfer.HoldsMatrixSector.slot_rank (terminalHead model w).U.L k
      (heads.tag w j) (heads.matrix w j k) (by simpa only [Fintype.card_prod,pow_two] using large)
    erw [← heads.guardedSlot_at w j.val k] at physical
    rw [heads.geometricShape_at w j k]
    have h := (rank (slotNumber (model := model) w k)).symm.trans physical
    nlinarith
  · have missing : ∀ k : (terminalHead model w).U.L.I,slotNumber (model := model) w k ≠ i := by
      simpa using found
    have h := rank i
    rw [heads.guardedSlot_absent w j.val i missing,Matrix.rank_zero] at h
    rw [heads.geometricShape_absent w j i missing]
    nlinarith

end Holant.Oracle.Modular.TerminalProjectors
