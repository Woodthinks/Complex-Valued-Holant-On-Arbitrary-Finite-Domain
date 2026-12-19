import Holant.ClassicalHilbertGram
import Holant.ClassicalLiftDrop

/-!
# Matrix wires from a single position exchange

The same reshuffling changes a rank-one swap into a projection in
matrix space and changes a product of marginals into an outer product.
This keeps all spectator dimensions explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

def turn (T : Op (X × X)) : Op (X × X) :=
  Matrix.of fun p q => T (p.1,q.2) (p.2,q.1)

theorem turn_eq [DecidableEq X] (T : Op (X × X)) :
    turn T = Register.reverseLast (T * flipGate (Equiv.prodComm X X)) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  exact (mul_flip (Equiv.prodComm X X) T (x,w) (z,y)).symm

omit [Fintype X] in
theorem turn_mul (z : ℂ) (T : Op (X × X)) :
    turn (z • T) = z • turn T := rfl

omit [Fintype X] in
theorem turn_simple (T : Op X) (h : Tᴴ = T) :
    turn (T ⊗ₖ T) = vecMulVec (pack T) (star (pack T)) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  change T x y * T w z = T x y * Tᴴ w z
  rw [h]

omit [Fintype X] in
theorem turn_exchange (U : Matrix X (A × B) ℂ) :
    turn (expand (U ⊗ₖ U) (flipGate (swapLeft A B))) = raw U * (raw U)ᴴ := by
  rw [opposite]
  ext ⟨x,y⟩ ⟨z,w⟩
  simp only [turn,Matrix.of_apply,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : (action U (Matrix.single a b 1))ᴴ = action U (Matrix.single b a 1) := by
    rw [action_star]
    simp
  change _ = (raw U).col (a,b) (x,y) * star ((raw U).col (a,b) (z,w))
  rw [column,← he]
  rfl

def space (U : Matrix X (A × B) ℂ) := lift U * (lift U)ᴴ

omit [Fintype X] in
theorem turn_space [Nonempty B] (U : Matrix X (A × B) ℂ) :
    turn (expand (U ⊗ₖ U) (flipGate (swapLeft A B))) =
      (Fintype.card B : ℂ) • space U := by
  rw [turn_exchange,space,lift,Matrix.conjTranspose_smul,real,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul,mul_assoc,mul_comm (↑(Fintype.card B) : ℂ),unit,one_smul]

omit [Fintype X] in
theorem turn_axis {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
    (W : Matrix X (Change.Config T) ℂ) (i : I) :
    turn (exchange W {i}) = (Fintype.card (rest T i) : ℂ) • space (Slot.chart W i) := by
  rw [exchange_chart,turn_space]

end Slot.Hilbert

end Holant.Pauli

