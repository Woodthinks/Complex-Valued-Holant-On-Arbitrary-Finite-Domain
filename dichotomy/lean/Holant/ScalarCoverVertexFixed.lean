import Holant.ScalarCoverSlotPacket

/-! Exact matrix representatives are transported through the same
slot maps as the measured rank-one projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix JointFrame
open scoped Classical
variable {k X Y D : Type} [Field k] [Fintype X] [Fintype Y]

theorem fixed_reindex (e : Y ≃ X) (Q : Relay.Label X k) (M : Matrix X X k)
    (fixed : Q *ᵥ flat M = flat M) :
    Q.submatrix (e.prodCongr e) (e.prodCongr e) *ᵥ flat (M.submatrix e e) =
      flat (M.submatrix e e) := by
  funext i
  refine Eq.trans ?_ (congrFun fixed (e.prodCongr e i))
  exact Fintype.sum_equiv (e.prodCongr e) _ _ fun _ => rfl

theorem fixed_shift [DecidableEq Y] (N : Matrix Y Y k)
    (H L : Matrix Y Y k) (inverse : L * H = 1)
    (Q R : Relay.Label Y k) (move : R = stack H L * Q * stack L H)
    (fixed : Q *ᵥ flat N = flat N) :
    R *ᵥ flat (H * N * L) = flat (H * N * L) := by
  rw [move,← Matrix.mulVec_mulVec,← flat_stack]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inverse,Matrix.one_mul,
    Matrix.mul_assoc,inverse,Matrix.mul_one,← Matrix.mulVec_mulVec,fixed,flat_stack]

theorem fixed_slot [DecidableEq X] [DecidableEq Y] [Fintype D]
    (old new : X ≃ Y) (H L : Matrix X X k) (inverse : L * H = 1)
    (U A : Matrix (D × D) (X × X) k) (V B : Matrix (X × X) (D × D) k)
    (vu : V * U = 1)
    (forward : A = U * stack L H)
    (backward : B = stack H L * V)
    (Q : Relay.Label X k) (R : Relay.Label Y k)
    (read : R.submatrix (new.prodCongr new) (new.prodCongr new) = B * (U * Q * V) * A)
    (M : Matrix X X k) (fixed : Q *ᵥ flat M = flat M) :
    let P := M.submatrix old.symm old.symm
    let H' := H.submatrix new.symm old.symm
    let L' := L.submatrix old.symm new.symm
    R *ᵥ flat (H' * P * L') = flat (H' * P * L') := by
  have undo : L.submatrix old.symm new.symm * H.submatrix new.symm old.symm = 1 := by
    rw [Matrix.submatrix_mul_equiv,inverse]
    simp
  exact fixed_shift _ _ _ undo _ _
    (slotPacket_move false old new H L U A V B vu forward backward Q R read)
    (fixed_reindex old.symm Q M fixed)

end Holant.Oracle.Chart.Weyl
