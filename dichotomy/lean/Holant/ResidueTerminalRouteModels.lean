import Holant.ResidueTerminalProjectors
import Holant.ClassicalRouteChartFrame

/-! Use the terminal scan's sector labels and matrix-slot reads in
the regrouped route. Unused arithmetic slots are filled with zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors

open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent
  Many.Restart Pauli Pauli.Sites.Scan EmpiricalScan.NormalModel.Playback ClassicalSum.Cycle
  ClassicalSum.Cycle.Transition
open Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x, Field (J x)] [∀ x, Algebra (K x) (J x)]
  {ρ : ∀ x, AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x, (start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x, EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x, J x →ₐ[K x] Ω x}
  (p : TerminalProjectors (l := l) model scan θ) (w : (Data.HeadRequest (terminalData T G ρ e i₀ z)))

local notation "p₀" => terminalHead model w
local notation "a" => terminalFrame model w

def blockNumber : (p₀).U.J ↪ Fin d :=
  (p.tag w).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem blockNumber_tag (j : Cut.Used (p.P w)) : p.blockNumber w (p.tag w j) = j.val :=
  congrArg Subtype.val ((p.tag w).symm_apply_apply j)

def slotNumber (i : (p₀).U.L.I) : Fin d := ⟨(p₀).tag i,(p₀).bounded i⟩

def supportedSlot (i : (p₀).U.L.I) (j : Fin d) : Matrix (D × D) (D × D) (J w.1) :=
  if p.P w j = 0 then 0 else p.R w j (slotNumber (model := model) w i)

theorem supportedSlot_used (i : (p₀).U.L.I) (j : Cut.Used (p.P w)) :
    p.supportedSlot w i j.val = p.R w j.val (slotNumber (model := model) w i) := by simp [supportedSlot,j.property]

theorem supportedSlot_zero (i : (p₀).U.L.I) (j : Fin d) (h : p.P w j = 0) :
    p.supportedSlot w i j = 0 := by simp [supportedSlot,h]

theorem supportedSlot_holds (i : (p₀).U.L.I) (j : Cut.Used (p.P w)) :
    (a).HoldsMatrixSector (model w.1).model.place (θ w.1).toRingHom ((p₀).U.L.matrixSector i (p.tag w j)) (p.supportedSlot w i j.val) := by
  rw [p.supportedSlot_used]
  exact p.matrix w j i

theorem supportedSlot_holds_opposite (i : (p₀).U.L.I) (j : Cut.Used (p.P w)) :
    (a).dual.HoldsMatrixSector (model w.1).model.place (θ w.1).toRingHom ((p₀).U.L.matrixSector i (p.tag w j))ᵀ (p.supportedSlot w i j.val)ᵀ :=
  (p.supportedSlot_holds w i j).transpose

theorem slot_on_sector (i : (p₀).U.L.I) (j : Fin d) :
    Y (p.P w j) * p.supportedSlot w i j = p.supportedSlot w i j ∧
      p.supportedSlot w i j * Y (p.P w j) = p.supportedSlot w i j := by
  by_cases hj : p.P w j = 0
  · rw [p.supportedSlot_zero w i j hj,Matrix.mul_zero,Matrix.zero_mul]
    exact ⟨rfl,rfl⟩
  · let t : Cut.Used (p.P w) := ⟨j,hj⟩
    let label := p.tag w t
    let Q := (p₀).U.L.matrixSector i label
    let P := (p₀).U.E label
    have adjP : Pᴴ = P := (p₀).U.panel.sectors.adj label
    have adjQ : Qᴴ = Q := ((p₀).U.L.matrix_sectors i (p₀).U.panel.sectors).adj label
    have left : Channel.paired P P * Q = Q := (p₀).U.L.in_place i label
    have right := congrArg Matrix.conjTranspose left
    rw [Matrix.conjTranspose_mul,Channel.paired_star,adjP,adjQ] at right
    have same : Channel.paired P P = Y P := by
      rw [Channel.paired,adjP]
      exact (conjugation_eq_pair P P).symm
    rw [same] at left right
    exact (p.supportedSlot_holds w i t).supported (p.scalar w t) left right

theorem orth_slot (i i' : (p₀).U.L.I) (j k : Fin d) (h : j ≠ k) :
    p.supportedSlot w i j * p.supportedSlot w i' k = 0 := by
  have orth : Y (p.P w j) * Y (p.P w k) = 0 := by
    rw [C_mul_C,(p.padded w).orth j k h,(p.padded w).orth k j h.symm]
    ext u v
    simp [C,conjugation]
  calc
    _ = (p.supportedSlot w i j * Y (p.P w j)) * (Y (p.P w k) * p.supportedSlot w i' k) := by
      rw [(p.slot_on_sector w i j).2,(p.slot_on_sector w i' k).1]
    _ = p.supportedSlot w i j * (Y (p.P w j) * Y (p.P w k)) * p.supportedSlot w i' k := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [orth,Matrix.mul_zero,Matrix.zero_mul]

theorem supportedSlot_route (i : (p₀).U.L.I) (j : Cut.Used (p.P w))
    {m : ℕ} (a₀ : Fin m ≃ D × D) :
    (Pauli.Route.Comparison.ofSpinFrames a₀ (model w.1).model.place.A.subtype (model w.1).model.place.reduce (θ w.1).toRingHom Subtype.val_injective).reads
      (a).routeSpin (a).routeSpin
      (Y (((p₀).U.L.matrixSector i (p.tag w j)).submatrix a₀ a₀))
      (Y ((p.supportedSlot w i j.val).submatrix a₀ a₀)) :=
  (p.supportedSlot_holds w i j).toRoute a₀

end Holant.Oracle.Modular.TerminalProjectors
