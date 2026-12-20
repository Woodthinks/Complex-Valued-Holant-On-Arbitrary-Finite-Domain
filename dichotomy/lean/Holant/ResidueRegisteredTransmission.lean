import Holant.ClassicalRouteInput
import Holant.ClassicalControlledClasp

/-! Contracting a controlled center with both copies of a local
transition transports it to the new matrix space. All operations use
the original sector register. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Route Conditional Display
open scoped Classical Kronecker MatrixOrder ComplexOrder

theorem trace_center {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F : Matrix Y X ℂ) (M : Op X) :
    let a := fun p : Y × X => F p.1 p.2
    Channel.left (Matrix.vecMulVec a (star a) * ((1 : Op Y) ⊗ₖ M)) =
      F * Mᵀ * Fᴴ := by
  dsimp only
  ext x y
  simp only [Channel.left,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.vecMulVec_apply,Matrix.kronecker_apply,Pi.star_apply,Matrix.one_apply,
    Matrix.conjTranspose_apply,Matrix.transpose_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [mul_right_comm]
  · intro z _ ne
    simp [ne]

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  {R : Placement C D X} {T : Placement C D Y}
  {F : h.J → Route.Map X Y} {M : h.J → Op (X × X)}

include H in
theorem transmit_center (gate : Route.Available S h.P h.E R T F)
    (input : h.Controls (Physical.matrices R) M) :
    h.Controls (Physical.matrices T) (fun j => F j * (M j)ᵀ * (F j)ᴴ) := by
  let a := fun j (p : (Y × Y) × (X × X)) => F j p.1 p.2
  have raw := Route.vectorize H h.code gate
  rw [Physical.dual_pair] at raw
  have order := (interleave T T.dual R R.dual).seq
    ((swap T R).parallel (swap T.dual R.dual))
  have grouped : h.Controls ((Physical.matrices T).pair (Physical.matrices R))
      (fun j => Matrix.vecMulVec (a j) (star (a j))) := by
    have rearranged := ((same h.P).parallel order).move raw
    rw [control_move] at rearranged
    exact rearranged
  have product := controls_mul h grouped (controls_pair H h (controls_one H h (Physical.matrices T)) input)
  have partialTrace := controls_left h product
  exact (congrArg (h.Controls (Physical.matrices T)) (funext fun j => trace_center (F j) (M j))).mp partialTrace

end Holant.Pauli.History
