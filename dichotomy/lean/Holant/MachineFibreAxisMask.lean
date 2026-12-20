import Holant.ScalarCoverAxes
import Holant.MachineTerminalSlotWordEquiv

/-! The axis carrier at a wire is common to its two ends. Its matrix
embedding can be read in either local block using the same word map. -/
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


open Oracle.Chart.JointFrame Oracle.Chart.Weyl

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisRead_word (u : Ω × V) (i : W.Positions u.2)
    (y : localGrouped x u i.1) :
    B.coverSlot edge x h u i.1 y ((B.rename ⟨u.2,i.1⟩).axis i.2) =
      B.axisRead edge x h u i (y i.2) := by
  have transport {J L : Type} {Y : J → L → Type} {a b : J} (e : a = b)
      (j : L) (g : Config (Y a)) :
      (Equiv.cast (congrArg (fun z => Config (Y z)) e) g) j =
        Equiv.cast (congrArg (fun z => Y z j) e) (g j) := by subst b; rfl
  let R := B.rename ⟨u.2,i.1⟩
  let Z := (W.item (headAt pin (pin ⟨u.2,i.1⟩).1)).L.T
  let a := (x u.1 u.2).val i.1
  let e := B.coverBlock edge x h u i.1
  let j := R.axis i.2
  exact (transport (Y := Z) e j (R.words a y)).trans
    (congrArg (Equiv.cast (congrArg (fun z => Z z j) e)) (R.reads a y i.2))

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisRead_mask {K : Type} [Field K] (u : Ω × V) (i : W.Positions u.2)
    (U : Matrix D (B.coverCarrier x (coverSides (pin:=pin) edge ⟨u,i.1⟩).1) K)
    (L : Matrix (B.coverCarrier x (coverSides (pin:=pin) edge ⟨u,i.1⟩).1) D K) :
    let w := (coverSides (pin:=pin) edge ⟨u,i.1⟩).1
    let J := (W.item (headAt pin w.2)).L.T (B.coverSector x w)
    let k : (W.item (headAt pin w.2)).L.I := (B.rename ⟨u.2,i.1⟩).axis i.2
    let z := B.coverSlot edge x h u i.1
    let t := B.axisRead edge x h u i
    let f := t.prodCongr t
    let U₀ := U.submatrix id z
    let L₀ := L.submatrix z id
    (stack U L * slotEmbedding (A := J) k).submatrix id f = stack U₀ L₀ * slotEmbedding i.2 ∧
    (slotReadback (A := J) k * stack L U).submatrix f id = slotReadback i.2 * stack L₀ U₀ := by
  let z := B.coverSlot edge x h u i.1
  let R := B.rename ⟨u.2,i.1⟩
  have hu : (U.submatrix id z).submatrix id z.symm = U := by
    ext a b
    exact congrArg (U a) (z.apply_symm_apply b)
  have hl : (L.submatrix z id).submatrix z.symm id = L := by
    ext a b
    exact congrArg (fun i => L i b) (z.apply_symm_apply a)
  have result := slotWord_lift
    (A := (W.item ⟨u.2,i.1⟩).L.T ((x u.1 u.2).val i.1))
    (B := (W.item (headAt pin (coverSides (pin:=pin) edge ⟨u,i.1⟩).1.2)).L.T
      (B.coverSector x (coverSides (pin:=pin) edge ⟨u,i.1⟩).1)) R.axis.toEmbedding
    (fun j => B.axisRead edge x h u ⟨i.1,j⟩) z
    (fun y j => B.axisRead_word edge x h u ⟨i.1,j⟩ y)
    (fun j missing => False.elim (missing (R.axis.symm j) (R.axis.apply_symm_apply j)))
    (U.submatrix id z) (L.submatrix z id) i.2
  dsimp only at result
  rw [hu,hl] at result
  exact result

end Holant.Pauli.Sites.Selection.Plan.Viewed
