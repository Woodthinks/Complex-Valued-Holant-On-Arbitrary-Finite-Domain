import Holant.ResidueTerminalSectorRank
import Holant.MachineTerminalShapePadding

/-! Number the actual slots of a terminal head and pad the unused
numbers with dimension one in its joint tensor word. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Many.Restart Pauli Descent
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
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

def numberedSlots (_heads : TerminalProjectors (l := l) model scan θ) (w : Head) : (terminalHead model w).U.L.I ↪ Fin d where
  toFun := slotNumber (model := model) w
  inj' := fun _ _ h => (terminalHead model w).distinct (congrArg Fin.val h)

omit [(x : X) → Fintype (J x)] in
theorem geometricSlot_le (w : Head) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) :
    Fintype.card ((terminalHead model w).U.L.T (heads.tag w j) i) ≤ d := by
  let grid := (terminalHead model w).U.L
  let tag := heads.tag w j
  let pos := grid.position i tag
  have rank := Matrix.rank_mul_le_right posᴴ pos
  rw [grid.position_iso i tag,Matrix.rank_one] at rank
  have bound := rank.trans (Matrix.rank_le_card_height pos)
  rw [Fintype.card_prod] at bound
  exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans bound

def geometricSize (w : Head) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) : Fin (d + 1) :=
  ⟨Fintype.card ((terminalHead model w).U.L.T (heads.tag w j) i),
    Nat.lt_succ_of_le (heads.geometricSlot_le w j i)⟩

def geometricShape (w : Head) (j : Cut.Used (heads.P w)) : Shape (Fin d) d :=
  paddedShape (heads.numberedSlots w) (heads.geometricSize w j)

omit [(x : X) → Fintype (J x)] in
theorem geometricShape_at (w : Head) (j : Cut.Used (heads.P w))
    (i : (terminalHead model w).U.L.I) :
    (heads.geometricShape w j (slotNumber (model := model) w i)).val =
      Fintype.card ((terminalHead model w).U.L.T (heads.tag w j) i) := by
  exact congrArg Fin.val (paddedShape_at (heads.numberedSlots w) (heads.geometricSize w j) i)

omit [(x : X) → Fintype (J x)] in
theorem geometricShape_absent (w : Head) (j : Cut.Used (heads.P w)) (i : Fin d)
    (missing : ∀ k : (terminalHead model w).U.L.I,slotNumber (model := model) w k ≠ i) :
    (heads.geometricShape w j i).val = 0 := by
  rw [geometricShape,paddedShape_absent _ _ i missing]

omit [(x : X) → Fintype (J x)] in
theorem geometricShape_sector_rank (w : Head) (j : Cut.Used (heads.P w))
    (large : d < p w.1) :
    Fintype.card (ShapeWord (heads.geometricShape w j)) =
      ((heads.P w j.val).map (θ w.1).toRingHom).rank := by
  rw [heads.sector_rank_product w j large]
  exact paddedShape_card (heads.numberedSlots w) (heads.geometricSize w j)
    (fun _ => Fintype.card_pos)

end Holant.Oracle.Modular.TerminalProjectors
