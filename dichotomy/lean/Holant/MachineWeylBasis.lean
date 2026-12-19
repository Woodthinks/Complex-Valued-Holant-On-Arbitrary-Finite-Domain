import Holant.MachineWeylTest
import Holant.MachineStackCoordinates

/-!
# Covariance of the line fitting equations

A change of physical basis conjugates each operator and acts on
its vectorization by the corresponding product with the dual.
This is the matrix action returned by the two push tests.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
open scoped Kronecker
variable {D I G B k : Type} [Field k] [Fintype D]

theorem flat_move (S M T : Matrix D D k) :
    flat (S * M * T) = Stack.action S T *ᵥ flat M := by
  funext p
  rcases p with ⟨i,j⟩
  simp only [flat,Matrix.mul_apply,Finset.sum_mul,Stack.action,Matrix.mulVec,
    dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem flat_scale (P M : Matrix D D k) (c : k)
    (Q : Matrix (D × D) (D × D) k) (h : Q *ᵥ flat P = flat P) (e : M = c • P) :
    Q *ᵥ flat M = flat M := by
  subst M
  change Q *ᵥ (c • flat P) = c • flat P
  rw [Matrix.mulVec_smul,h]

variable [Fintype G] [AddCommGroup G] [AddCommGroup B] [DecidableEq G] [DecidableEq D]
  {P : Characters G B k} {U : Matrix D G k} {V : Matrix G D k}
  {S T : Matrix D D k} {Q : I → Matrix (D × D) (D × D) k}

theorem Coordinates.move (h : Coordinates Q U V P) (st : S * T = 1) (ts : T * S = 1) :
    Coordinates (fun i => Stack.action S T * Q i * Stack.action T S) (S * U) (V * T) P := by
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc U,h.forward,Matrix.one_mul,st]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc T,ts,Matrix.one_mul,h.inverse]
  intro a b
  obtain ⟨i,hi⟩ := h.line a b
  refine ⟨i,?_⟩
  have e : S * U * P.action a b * (V * T) = S * (U * P.action a b * V) * T := by
    simp only [Matrix.mul_assoc]
  rw [e,flat_move,Matrix.mulVec_mulVec,Matrix.mul_assoc _ (Stack.action T S),
    Stack.inv ts,Matrix.mul_one,← Matrix.mulVec_mulVec,hi]

end Holant.Oracle.Chart.Weyl
