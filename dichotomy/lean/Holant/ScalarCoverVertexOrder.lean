import Holant.ScalarCoverTileOperator

/-! Exact eigenvalues commute with the register ordering. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {I Y K : Type} {s : Finset I} {D : I → Type} {A : Y → Type}
  (R : Y ≃ ↥s) (read : ∀ i,D (R i).val ≃ A i)
  (M : ∀ i : s,Matrix (D i.val) (D i.val) K)

variable [Field K] [Fintype Y]

variable [DecidableEq I] [DecidableEq Y] [∀ i,Fintype (D i)] [∀ j,Fintype (A j)]


theorem registerOperator_eigen (f : Slice D s → K) (c : K) :
    Weyl.kron M *ᵥ f = c • f ↔
      Weyl.kron (registerOperator R read M) *ᵥ (f ∘ registerSource R read) =
        c • (f ∘ registerSource R read) := by
  rw [registerOperator_mulVec]
  constructor
  · intro eq
    rw [eq]
    rfl
  · intro eq
    funext a
    obtain ⟨x,rfl⟩ := (Weyl.positions R read).symm.surjective a
    exact congrFun eq x

end Holant.Pauli.Change.Ready.Retained
