import Holant.ScalarCoverTileOrder

/-! A retained observable and its action are transported by exactly
the same position and spin equivalences as the row in a terminal tile. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {I Y K : Type} {s : Finset I} {D : I → Type} {A : Y → Type}
  (R : Y ≃ ↥s) (read : ∀ i,D (R i).val ≃ A i)
  (M : ∀ i : s,Matrix (D i.val) (D i.val) K)

def registerOperator (j : Y) : Matrix (A j) (A j) K :=
  (M (R j)).submatrix (read j).symm (read j).symm

variable [Field K] [Fintype Y]

theorem registerOperator_kron (a b : ∀ j,A j) :
    Weyl.kron (registerOperator R read M) a b =
      Weyl.kron M (registerSource R read a) (registerSource R read b) := by
  apply Fintype.prod_equiv R
  intro i
  rw [registerSource_apply,registerSource_apply]
  rfl

variable [DecidableEq I] [DecidableEq Y] [∀ i,Fintype (D i)] [∀ j,Fintype (A j)]

theorem registerOperator_mulVec (f : Slice D s → K) :
    Weyl.kron (registerOperator R read M) *ᵥ (f ∘ registerSource R read) =
      (Weyl.kron M *ᵥ f) ∘ registerSource R read := by
  funext a
  apply Fintype.sum_equiv (Weyl.positions R read).symm
  intro b
  exact congrArg (· * f (registerSource R read b)) (registerOperator_kron R read M a b)

theorem registerOperator_sample (f g : Slice D s → K) :
    (g ∘ registerSource R read) ⬝ᵥ (Weyl.kron (registerOperator R read M) *ᵥ
      (f ∘ registerSource R read)) = g ⬝ᵥ (Weyl.kron M *ᵥ f) := by
  rw [registerOperator_mulVec]
  exact Fintype.sum_equiv (Weyl.positions R read).symm _ _ (fun _ => rfl)

end Holant.Pauli.Change.Ready.Retained
