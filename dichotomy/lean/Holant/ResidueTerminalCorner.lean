import Holant.ResidueTerminalRouteGuard
import Holant.MachineMultiSlotSupported

/-! Every live guarded slot acts inside its terminal sector. The
joint chart may therefore be constructed in the active corner. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Oracle.Chart.JointFrame Many.Restart Pauli Pauli.Sites.Scan
open ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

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
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → Fintype (J x)] in
theorem guardedSlot_support (w : Head) (j : Cut.Used (heads.P w)) (i : Fin d) :
    Y (heads.P w j.val) * heads.guardedSlot w j.val i = heads.guardedSlot w j.val i ∧
      heads.guardedSlot w j.val i * Y (heads.P w j.val) = heads.guardedSlot w j.val i := by
  by_cases found : ∃ k : (terminalHead model w).U.L.I,slotNumber (model := model) w k = i
  · obtain ⟨k,rfl⟩ := found
    rw [heads.guardedSlot_at,← heads.supportedSlot_used w k j]
    exact heads.slot_on_sector w k j.val
  · have z := heads.guardedSlot_absent w j.val i (by simpa using found)
    rw [z,Matrix.mul_zero,Matrix.zero_mul]
    exact ⟨rfl,rfl⟩

omit [(x : X) → Fintype (J x)] in
theorem guardedSlot_corner {B : Type} [Fintype B] (w : Head)
    (j : Cut.Used (heads.P w)) (U : Matrix D B (J w.1)) (V : Matrix B D (J w.1))
    (uv : U * V = heads.P w j.val) (i : Fin d) :
    heads.guardedSlot w j.val i =
      stack U V * (stack V U * heads.guardedSlot w j.val i * stack U V) * stack V U := by
  have left := (heads.guardedSlot_support w j i).1
  have right := (heads.guardedSlot_support w j i).2
  have projector : stack U V * stack V U = Y (heads.P w j.val) := by
    rw [stack_mul,uv,Y,conjugation_eq_pair]
    rfl
  calc
    _ = Y (heads.P w j.val) * heads.guardedSlot w j.val i * Y (heads.P w j.val) := by rw [left,right]
    _ = _ := by rw [← projector]; simp only [Matrix.mul_assoc]

omit [(x : X) → Fintype (J x)] in
theorem supported_of_corner {B : Type} [Fintype B] (w : Head)
    (j : Cut.Used (heads.P w)) (U : Matrix D B (J w.1)) (V : Matrix B D (J w.1))
    (uv : U * V = heads.P w j.val) (vu : V * U = 1) (s : Shape (Fin d) d)
    (h : Supported d (J w.1) 1
      (fun i => stack V U * heads.guardedSlot w j.val i * stack U V) s) :
    Supported d (J w.1) (heads.P w j.val) (heads.guardedSlot w j.val) s :=
  h.expand_corner (heads.P w j.val) (heads.guardedSlot w j.val) _ s U V uv vu
    (heads.guardedSlot_corner w j U V uv)

end Holant.Oracle.Modular.TerminalProjectors
