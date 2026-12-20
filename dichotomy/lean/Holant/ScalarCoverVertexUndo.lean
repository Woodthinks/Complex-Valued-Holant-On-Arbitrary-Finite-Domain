import Holant.ScalarCoverVertexLetter

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl.LetterLift
open Matrix Descent Pauli Channel Gauge Pauli.Change

theorem inverse_frame {L D : Type} [Field L] [Fintype D] [DecidableEq D]
    {ν : Place L} (R : Gauge.Rot D) (T : Channel.Op D) {H : LetterLift ν D}
    (h : H.Represents (R.val * T * R.valᴴ)) (iso : Tᴴ * T = 1) :
    H.V * H.U = 1 := by
  apply h.inverse
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.valᴴ,rot_left,Matrix.one_mul,← Matrix.mul_assoc Tᴴ,
    iso,Matrix.one_mul,rot_right]

end Holant.Oracle.Chart.Weyl.LetterLift
