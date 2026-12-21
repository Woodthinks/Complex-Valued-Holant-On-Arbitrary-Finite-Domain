import Framework.CyclicQuotient
import Mathlib.Logic.Equiv.Fin.Rotate

/-! One cyclic permutation on each variable's occurrences. A state assignment is invariant under this permutation exactly when it is constant throughout every fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic


variable {S B X : Type}

theorem constant {n : ℕ} (f : Fin n → S) (t : ∀ i, f (finRotate n i)=f i) (i j : Fin n) :
    f i=f j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have k (s : Fin (n+1)) : f s=f 0 := by
      induction s using Fin.induction with
      | zero => rfl
      | succ a h =>
        rw [show a.succ=finRotate _ a.castSucc from (finRotate_of_lt a.isLt).symm]
        exact (t _).trans h
    exact (k i).trans (k j).symm

variable [Fintype B]

def rotate (B : Type) [Fintype B] : Equiv.Perm B :=
  (Fintype.equivFin B).trans ((finRotate _).trans (Fintype.equivFin B).symm)

theorem along (f : B → S) (h : ∀ i, f (rotate B i)=f i) (i j : B) : f i=f j := by
  let e := Fintype.equivFin B
  have k (t) : (f ∘ e.symm) (finRotate _ t)=(f ∘ e.symm) t := by
    have u := h (e.symm t)
    simpa [rotate,e] using u
  simpa using constant _ k (e i) (e j)

variable [DecidableEq X] (u : B → X)

def cycle : Equiv.Perm B := (Equiv.sigmaFiberEquiv u).symm.trans
  ((Equiv.sigmaCongrRight (fun _ => rotate _)).trans (Equiv.sigmaFiberEquiv u))

theorem atCycle (x : X) (j : {i : B // u i=x}) : cycle u j=(rotate _ j).val := by
  let e := Equiv.sigmaFiberEquiv u
  change cycle u (e ⟨x,j⟩)=_
  unfold cycle
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem within (j : B) : u (cycle u j)=u j := by
  rw [atCycle u (u j) ⟨j,rfl⟩]
  exact (rotate {i : B // u i=u j} ⟨j,rfl⟩).property

theorem consistent (z : B → S) (h : ∀ i, z (cycle u i)=z i) (i j : B) (t : u i=u j) : z i=z j := by
  let f := fun y : {x : B // u x=u j} => z y.val
  have k (y) : f (rotate _ y)=f y := by
    rw [show f (rotate _ y)=z (cycle u y.val) from congrArg z (atCycle u (u j) y).symm]
    exact h _
  exact along f k ⟨i,t⟩ ⟨j,rfl⟩

end Holant.Framework.Cyclic
