import Holant.ClassicalRoutePhysicalMenu
import Holant.MachineFibreSlotBaseChange
import Holant.MachineTerminalJointWordRead
import Holant.ResidueTerminalSelectedRouteEnd

/-! Fix the sector, shape, and oriented lift before numbering the
matrix alphabet. Undoing the numbering changes only the statement of
the projector law, never the embedding or the retraction. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Many.Restart Pauli Pauli.Sites.Scan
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
local notation "d" => Fintype.card D
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

open Oracle.Transfer Oracle.Tour Oracle.Book

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)

  (x : X) (u : Oracle.Tour.End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))
  (j : Fin (Fintype.card D)) (nz : heads.P ⟨x,((terminalData T G ρ e i₀ z) x).formalWire u⟩ j ≠ 0)

local notation "head₀" => (⟨x,(S x).formalWire u⟩ : Data.HeadRequest S)
local notation "slot₀" => ((S x).formalSlot u)
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "fit₀" => ((joint.books j).fit ⟨head₀,nz⟩)

abbrev nativeShape := joint.selectedShape head₀ j nz
local notation "shape₀" => (heads.nativeShape joint x u j nz)

abbrev nativeLetters := JointFrame.ShapeLetter shape₀ slot₀
local notation "letters₀" => (heads.nativeLetters joint x u j nz)

variable (pos : 0 < (heads.nativeShape joint x u j nz (((terminalData T G ρ e i₀ z) x).formalSlot u)).val)
    {p : ℕ} [CharP (J x) p] (large : Fintype.card D < p)

def nativeSlot :
    SlotLift (Oracle.Chart.oriented u.2 (heads.guardedSlot head₀ j slot₀)) letters₀ :=
  ((fit₀).routeShapeSlot slot₀ pos (JointFrame.shape_unit (J x) large shape₀ slot₀)).oriented u.2

local notation "sector₀" => (Data.routeProjector heads.routeTable num x u j)
local notation "field₀" => (θ x).toRingHom

def extendedSlot :
    SlotLift (((sector₀).submatrix (num).symm (num).symm).map field₀) letters₀ := by
  let s := (heads.nativeSlot joint x u j nz pos large).mapField field₀
  refine ⟨s.U,s.V,s.project.trans ?_,s.inverse⟩
  ext a b
  change field₀ (Oracle.Chart.oriented u.2 (heads.guardedSlot head₀ j slot₀) a b) =
    field₀ (Oracle.Chart.oriented u.2 (heads.guardedSlot head₀ j slot₀)
      ((num) ((num).symm a)) ((num) ((num).symm b)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [(x : X) → Fintype (J x)] in
theorem extendedSlot_trace : (heads.extendedSlot joint x u j nz pos large).TraceLaw :=
  ((fit₀).routeShapeSlot_directed_trace field₀ slot₀ pos large u.2).of_matrices rfl rfl

end Holant.Oracle.Modular.TerminalProjectors
