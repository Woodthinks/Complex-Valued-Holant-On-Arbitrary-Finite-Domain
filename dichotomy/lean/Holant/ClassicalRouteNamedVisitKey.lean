import Holant.ClassicalRouteNamedHistory
import Holant.ClassicalRouteActualHistory
import Holant.ClassicalRoutePhysicalReads

/-! Number the complex history by the names produced at the terminal
scan, keeping the physical anchor and every transfer unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Slot.Toral Slot.Hilbert Oracle.Transfer Route
open scoped Classical

variable {α D V X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {b n : ℕ}

variable (name : BlockNames W b)

/-- A named physical visit is filtered by the actual transition and
retains the independent source and outgoing-wire sector labels. -/
theorem NumberedVisit.named_key_at
    (H : Pauli.Physical S) (hf : W.Flat f) (v : V) (i j : W.Positions v) (different : i ≠ j)
    (a : W.LabelsAt v) :
    let start : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let finish := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    let visit : NumberedVisit W he start finish := ⟨v,i,j,different,rfl,rfl⟩
    (visit.named name H hf).key a =
      if (W.transition f v i j a).submatrix ((matrixAlphabet D).prodCongr (matrixAlphabet D))
          ((matrixAlphabet D).prodCongr (matrixAlphabet D)) = 0 then none
      else some (name start (a i.1),name finish ((W.wireIndex he ⟨v,j.1⟩).label (a j.1)),
        (W.transition f v i j a).submatrix ((matrixAlphabet D).prodCongr (matrixAlphabet D))
          ((matrixAlphabet D).prodCongr (matrixAlphabet D))) := by
  rfl

theorem NumberedVisit.named_key_live
    (H : Pauli.Physical S) (hf : W.Flat f) (v : V) (i j : W.Positions v) (different : i ≠ j)
    (a : W.LabelsAt v) (T : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ)
    (formula : W.transition f v i j a = T) (live : T ≠ 0) :
    let start : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let finish := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    let visit : NumberedVisit W he start finish := ⟨v,i,j,different,rfl,rfl⟩
    (visit.named name H hf).key a =
      some (name start (a i.1),name finish ((W.wireIndex he ⟨v,j.1⟩).label (a j.1)),
        T.submatrix ((matrixAlphabet D).prodCongr (matrixAlphabet D))
          ((matrixAlphabet D).prodCongr (matrixAlphabet D))) := by
  let e := (matrixAlphabet D).prodCongr (matrixAlphabet D)
  have nonzero : T.submatrix e e ≠ 0 := by
    intro zero
    apply live
    ext a b
    have h := congrFun (congrFun zero (e.symm a)) (e.symm b)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,Matrix.zero_apply] using h
  dsimp only
  rw [NumberedVisit.named_key_at,formula]
  exact ite_eq_right nonzero

theorem NumberedVisit.named_key_dead
    (H : Pauli.Physical S) (hf : W.Flat f) (v : V) (i j : W.Positions v) (different : i ≠ j)
    (a : W.LabelsAt v) (dead : W.ketAt f v a = 0) :
    let start : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let finish := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    let visit : NumberedVisit W he start finish := ⟨v,i,j,different,rfl,rfl⟩
    (visit.named name H hf).key a = none := by
  dsimp only
  rw [NumberedVisit.named_key_at,W.transition_inactive i j a different dead]
  simp

end Holant.Pauli.Sites.Selection
