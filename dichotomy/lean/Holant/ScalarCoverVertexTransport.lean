import Holant.ScalarCoverVertexLetter

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl.LetterLift
open Matrix Descent Pauli Channel Gauge Pauli.Sites.Selection

variable {L D E : Type} [Field L] {ν : Place L}

theorem transport [Fintype D] [Fintype E] (R T : Channel.Op D) (b : Bool) (e : E ≃ D)
    (S : Channel.Op E) (eq : S = faceMove b e R) {H : LetterLift ν D}
    (h : H.Represents (R * T * Rᴴ)) :
    (H.localOp b e).map ν.A.subtype =
      (H.scale b).val • (S * faceMove b e T * Sᴴ) := by
  rw [h.local_up,eq,faceMove_mul,faceMove_mul,faceMove_adj]

theorem blank [DecidableEq D] [DecidableEq E] (b : Bool) (e : E ≃ D) {H : LetterLift ν D}
    (h : H = idle ν D) :
    H.localOp b e = 1 ∧ H.scale b = 1 := by
  subst H
  constructor
  · ext a c
    simp only [localOp,idle,Matrix.transpose_one,ite_self,Matrix.submatrix_apply,
      Matrix.one_apply,e.injective.eq_iff]
  · simp [idle,scale]

end Holant.Oracle.Chart.Weyl.LetterLift
