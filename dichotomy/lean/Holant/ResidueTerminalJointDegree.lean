import Holant.MachineFibreJointDegree
import Holant.MachineTerminalGeometricRank
import Holant.ResidueTerminalRouteGuard

/-! The formal fibre slots selected by the numerical joint shape are
exactly the slots of the actual terminal head. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

variable (A : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)

omit [(x : X) → Fintype (J x)] in
theorem formalJointDegree_actual (large : ∀ x,d < p x) (x : X)
    (i : Fin ((S x).formalSize d)) :
    0 < Data.formalJointDegree A choice live x i ↔
      ∃ k : (terminalHead model ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩).U.L.I,
        slotNumber (model := model) ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩ k =
          (Data.PhysicalLayout.formalPlace (S x) i).2 := by
  let place := Data.PhysicalLayout.formalPlace (S x) i
  let w : Data.HeadRequest S := ⟨x,place.1⟩
  let j : Cut.Used (heads.P w) := ⟨choice x place.1,live x place.1⟩
  rw [Data.formalJointDegree_positive_iff A choice live large]
  change heads.guardedSlot w j.val place.2 ≠ 0 ↔
    ∃ k : (terminalHead model w).U.L.I,slotNumber (model := model) w k = place.2
  constructor
  · intro nonzero
    by_contra absent
    apply nonzero
    exact heads.guardedSlot_absent w j.val place.2 (by simpa using absent)
  · rintro ⟨k,h⟩
    have nonzero := heads.guardedSlot_live w j k
    rwa [h] at nonzero

omit [(x : X) → Fintype (J x)] in
/-- A numbered physical slot has exactly the alphabet size used by the
corresponding geometric slot of the terminal book. -/
theorem formalJointDegree_size [∀ x,CharP (Ω x) (p x)]
    (large : ∀ x,d ^ 2 < p x) (x : X) (i : Fin ((S x).formalSize d))
    (k : (terminalHead model ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩).U.L.I)
    (number : slotNumber (model := model) ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩ k =
      (Data.PhysicalLayout.formalPlace (S x) i).2) :
    Data.formalJointDegree A choice live x i =
      Fintype.card ((terminalHead model ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩).U.L.T
        (heads.tag ⟨x,(Data.PhysicalLayout.formalPlace (S x) i).1⟩
          ⟨choice x (Data.PhysicalLayout.formalPlace (S x) i).1,
            live x (Data.PhysicalLayout.formalPlace (S x) i).1⟩) k) := by
  let place := Data.PhysicalLayout.formalPlace (S x) i
  let w : Data.HeadRequest S := ⟨x,place.1⟩
  let j : Cut.Used (heads.P w) := ⟨choice x place.1,live x place.1⟩
  have bound : ∀ x,d < p x := fun x =>
    (Nat.le_mul_of_pos_right d Fintype.card_pos).trans_lt (by simpa only [pow_two] using large x)
  have numeric := Data.formalJointDegree_rank A choice live bound x i
  have physical := Oracle.Chart.Transfer.HoldsMatrixSector.slot_rank (terminalHead model w).U.L k
    (heads.tag w j) (heads.matrix w j k) (by simpa only [Fintype.card_prod,pow_two] using large x)
  erw [← heads.guardedSlot_at w j.val k,number] at physical
  change (heads.guardedSlot w j.val place.2).rank =
    (Data.formalJointDegree A choice live x i) ^ 2 at numeric
  rw [physical] at numeric
  nlinarith

end Holant.Oracle.Modular.TerminalProjectors
