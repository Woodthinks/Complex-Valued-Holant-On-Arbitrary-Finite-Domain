import Holant.MachineFibreMaskIncidence

/-! Local coordinates of a physical cover mask. -/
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

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisMask_local (u : Ω × V) (i : W.Positions u.2)
    (U : Matrix D (localGrouped x u i.1) K) (L : Matrix (localGrouped x u i.1) D K)
    (localMask :
      let E := inc K (PartialGrid.slot (B.loc ⟨u.2,i.1⟩) ((x u.1 u.2).val i.1))
      U = (g (pin ⟨u.2,i.1⟩).1).val * E ∧ L = Eᵀ * (g (pin ⟨u.2,i.1⟩).1).inv) :
    let w := (B.axisPin edge ⟨u,i⟩).1
    let l := B.axisRead edge x h u i
    let t := l.prodCongr l
    (B.axisMaskU x g w).submatrix id t = stack U L * slotEmbedding i.2 ∧
      (B.axisMaskV x g w).submatrix t id = slotReadback i.2 * stack L U := by
  let e := (coverSides (pin := pin) edge ⟨u,i.1⟩).1
  let z := B.coverSlot edge x h u i.1
  let G := B.headMaskU x g e
  let H := B.headMaskV x g e
  have wire := B.headMask_local edge x h g u i.1
  have left : G.submatrix id z = U := wire.1.trans localMask.1.symm
  have right : H.submatrix z id = L := wire.2.trans localMask.2.symm
  have result := B.axisRead_mask edge x h u i G H
  dsimp only at result
  rw [left,right] at result
  exact result

end Holant.Pauli.Sites.Selection.Plan.Viewed
