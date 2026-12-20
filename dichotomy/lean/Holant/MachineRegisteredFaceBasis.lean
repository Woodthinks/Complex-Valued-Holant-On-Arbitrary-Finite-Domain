import Holant.MachineWeylPhysical
import Holant.MachineFuseMirror
import Holant.ClassicalPacketFacing

/-! A wire changes a ket operator by entrywise conjugation. The
reflected packet uses transposed representatives. These operators
are on the same projective lines, with the inverse index at the
other end. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace Holant.Pauli
open Matrix Channel Many.Local

namespace Projective
variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
  (T : Projective X G)

def OnLine (M : Op X) : Prop := ∃ j c,M = (c : ℂ) • T.U j

theorem onLine_rep (j : G) : T.OnLine (T.U j) := ⟨j,1,(one_smul _ _).symm⟩

theorem onLine_fixed [Nonempty X] {M : Op X} (h : T.OnLine M) :
    ∃ j,T.lineProjector j *ᵥ Oracle.Chart.Weyl.flat M = Oracle.Chart.Weyl.flat M := by
  obtain ⟨j,c,hc⟩ := h
  exact ⟨j,Oracle.Chart.Weyl.flat_scale _ _ c _ (T.fixes _) hc⟩

theorem adjoint_onLine (j : G) : T.OnLine (T.U j)ᴴ := by
  obtain ⟨a,ha,h⟩ := T.closed j 0
  obtain ⟨b,hb,k⟩ := T.closed j (-j)
  rw [add_zero] at h
  rw [add_neg_cancel] at k
  have h₀ := congrArg (fun M => (T.U j)ᴴ * M) h
  rw [← Matrix.mul_assoc,T.unit,Matrix.one_mul,Matrix.mul_smul,T.unit] at h₀
  have eq := congrArg (fun M => (T.U j)ᴴ * M) k
  rw [← Matrix.mul_assoc,T.unit,Matrix.one_mul,h₀,smul_smul,Matrix.mul_smul,Matrix.mul_one] at eq
  exact ⟨-j,(b*a)⁻¹,by rw [eq,inv_smul_smul₀ (mul_ne_zero hb ha)]⟩

theorem onLine_facing {M : Op X} (h : T.OnLine M) : T.transposed.OnLine (faceAction true M) := by
  obtain ⟨i,c,rfl⟩ := h
  obtain ⟨j,b,hb⟩ := T.adjoint_onLine i
  refine ⟨j,star c * b,?_⟩
  change (c • T.U i)ᴴᵀ = _
  rw [Matrix.conjTranspose_smul,hb,smul_smul,Matrix.transpose_smul,T.transposed_U]

theorem onLine_facing_iff (M : Op X) : T.OnLine M ↔ T.transposed.OnLine (faceAction true M) := by
  refine ⟨T.onLine_facing,fun h => ?_⟩
  obtain ⟨i,c,e⟩ := T.transposed.onLine_facing h
  rw [transposed_U,transposed_U,Matrix.transpose_transpose] at e
  exact ⟨i,c,(show M = faceAction true (faceAction true M) by
    ext x y
    exact (star_star (M x y)).symm).trans e⟩

end Projective

namespace Slot

variable {A B D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (U : Matrix D (A × B) ℂ) (M : Op A)

omit [DecidableEq A] in
theorem action_facing (e : D ≃ D) (id : e = Equiv.refl D) :
    faceAction true (action U M) = action (Sites.reverse e U) (faceAction true M) := by
  subst e
  change (action U M)ᴴᵀ = action _ Mᴴᵀ
  rw [action_star,History.mirror_action]
  rfl

end Slot

end Holant.Pauli
