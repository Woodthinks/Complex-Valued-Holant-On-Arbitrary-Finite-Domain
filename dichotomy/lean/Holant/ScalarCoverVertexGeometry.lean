import Holant.ScalarCoverVertexLetter

/-! The integral projective representative in the chosen rotation. -/
set_option autoImplicit false
set_option maxHeartbeats 190000
noncomputable section

namespace Holant.Oracle.Chart.Weyl.LetterLift
open Matrix Descent Pauli Channel Gauge Holant.Oracle.Chart.Transfer
open scoped Classical
variable {L D : Type} [Field L] {ν : Place L} [Fintype D] [DecidableEq D]

theorem idle_frame (W : Rot D) (M : Channel.Op D) (h : M = 1) :
    (idle ν D).Represents (W.val * M * W.valᴴ) := by
  rw [h,Matrix.mul_one,rot_right]
  exact idle_represents

theorem exists_axis [Nonempty D] {G : Type} [Fintype G] [AddCommGroup G]
    (T : Projective D G) (W : Rot D) (i : G) (M : Channel.Op D) (h : M = T.U i)
    (hp : (Fintype.card D : L) ≠ 0)
    (listed : ∀ a b,T.changed W.val W.valᴴ i a b ∈ ν.A) :
    ∃ H : LetterLift ν D,H.Represents (W.val * M * W.valᴴ) ∧
      ∃ Q : Relay.Label D L,Along ν (T.changed W.val W.valᴴ i) Q ∧
        Q *ᵥ flat (H.U.map ν.reduce) = flat (H.U.map ν.reduce) := by
  let O : Matrix (D × D) (D × D) ν.A :=
    Matrix.of fun a b => ⟨T.changed W.val W.valᴴ i a b,listed a b⟩
  obtain ⟨H,rep,fixed⟩ := exists_of_projective (ν:=ν) T W i O rfl hp
  exact ⟨H,h.symm ▸ rep,O.map ν.reduce,⟨O,rfl,rfl⟩,fixed⟩

end Holant.Oracle.Chart.Weyl.LetterLift
