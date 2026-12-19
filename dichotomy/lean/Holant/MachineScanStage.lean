import Holant.MachineScanSeed
import Holant.ClassicalArrayTable

/-! Transfer of two disjoint groups of slots to independent copies. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


abbrev Reordered (X : Type) := X × (Pair X × X)

def order (X : Type) : Reordered X ≃ Four X where
  toFun x := ((x.1,x.2.1.1),(x.2.1.2,x.2.2))
  invFun x := (x.1.1,(x.1.2,x.2.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stage₂ (Q A B : Matrix (Pair X) (Pair X) K) (f : X → K) :
    Matrix (Reordered X) (Blank X) K :=
  ((1 : Matrix X X K) ⊗ₖ (A ⊗ₖ (1 : Matrix X X K))) *
    (stage Q B f).submatrix (order X) id

open Slot.Spread

omit [DecidableEq X] [Fintype X] in
theorem regroup (P : Channel.Op X) (R : Channel.Op (Pair X)) :
    ((P ⊗ₖ P) ⊗ₖ R).submatrix (order X) (order X) = P ⊗ₖ join P R := by
  ext ⟨a,⟨b,c⟩,d⟩ ⟨i,⟨j,k⟩,l⟩
  exact mul_assoc _ _ _

def influx (A P : Channel.Op (Pair X)) (E : Channel.Op X) :=
  (A ⊗ₖ (1 : Channel.Op X)) * join E P * (A ⊗ₖ (1 : Channel.Op X))

variable {E : I → Channel.Op X} {A B : Channel.Op (Pair X)}

omit [DecidableEq X] [Fintype X] in
theorem reorder_sum (L : I → Channel.Op (Four X)) :
    (∑ i, L i).submatrix (order X) (order X) = ∑ i, (L i).submatrix (order X) (order X) := by
  ext; simp [Matrix.sum_apply]

theorem paired₂ (h : Conditional.Sectors E) (a : Aᴴ = A) (b : Bᴴ = B) (f : X → ℂ) :
    stage₂ (Register.control E E) A B f * (stage₂ (Register.control E E) A B f)ᴴ =
    ∑ i, E i ⊗ₖ influx A (B * (vecMulVec (E i *ᵥ f) (star (E i *ᵥ f)) ⊗ₖ E i) * B) (E i) := by
  rw [stage₂,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc
    ((1 : Channel.Op X) ⊗ₖ (A ⊗ₖ (1 : Channel.Op X))),Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,paired h b f,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,a]
  simp only [reorder_sum,Matrix.mul_sum,Matrix.sum_mul,regroup,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,influx]

end Holant.Oracle.Chart.Purify
