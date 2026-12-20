import Holant.MachineFibreAxisMask
import Holant.ChannelFlagCoordinate
import Holant.ChannelFlagPartialGrid

/-! A canonical wire frame uses the original mask and the physical gauge.
Local renamings change only the coordinates of its rows and columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)

variable (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))


open Oracle.Chart.JointFrame Oracle.Chart.Weyl Channel.Filtration.Controlled Channel.Filtration.ReplayOp

variable {K : Type} [Field K] (g : C → (Matrix D D K)ˣ)

def headMaskU (e : Ω × C) : Matrix D (B.coverCarrier x e) K :=
  (g e.2).val * inc K (B.placedCarrier x e)

def headMaskV (e : Ω × C) : Matrix (B.coverCarrier x e) D K :=
  (inc K (B.placedCarrier x e))ᵀ * (g e.2).inv

def axisMaskU (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) :
    Matrix (D × D) (B.axisCarrier x e × B.axisCarrier x e) K :=
  stack (B.headMaskU x g e.1) (B.headMaskV x g e.1) * slotEmbedding e.2

def axisMaskV (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) :
    Matrix (B.axisCarrier x e × B.axisCarrier x e) (D × D) K :=
  slotReadback e.2 * stack (B.headMaskV x g e.1) (B.headMaskU x g e.1)

omit [Fintype Ω] [DecidableEq Ω] in
theorem headMask_local (u : Ω × V) (i : I u.2) :
    let w := (coverSides (pin:=pin) edge ⟨u,i⟩).1
    let z := B.coverSlot edge x h u i
    let L := inc K (PartialGrid.slot (B.loc ⟨u.2,i⟩) ((x u.1 u.2).val i))
    (B.headMaskU x g w).submatrix id z = (g w.2).val * L ∧
      (B.headMaskV x g w).submatrix z id = Lᵀ * (g w.2).inv := by
  let w := (coverSides (pin:=pin) edge ⟨u,i⟩).1
  let z := B.coverSlot edge x h u i
  have same (a : localGrouped x u i) :
      B.placedCarrier x w (z a) = PartialGrid.slot (B.loc ⟨u.2,i⟩) ((x u.1 u.2).val i) a := by
    symm
    apply congrArg (P.loc (pin ⟨u.2,i⟩).1)
    refine Sigma.ext (B.coverBlock edge x h u i) ?_
    exact (cast_heq _ _).symm
  have lift : (inc K (B.placedCarrier x w)).submatrix id z =
      inc K (PartialGrid.slot (B.loc ⟨u.2,i⟩) ((x u.1 u.2).val i)) := by
    ext a b
    simp only [inc,Matrix.submatrix_apply,Matrix.of_apply,id_eq,same]
  dsimp only [headMaskU,headMaskV]
  rw [← lift]
  constructor <;> ext <;> rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
