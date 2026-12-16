import Holant.ChannelLabelRecovery

/-!
# Exact classical operations on ambient wires

The boundary of a label is an ordinary matrix. The projector to that
subspace, equality of three labels and the all-ones vector are obtained by
positive powers of the recovered register, a cyclic trace, and closing
one pair of wires. No basis vector in a multiplicity space is inserted.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Interpolation Corners

omit [Fintype X] in
theorem expand_outer (A : Matrix X Z ℂ) (D : Op Z) :
    expand (paired A A) (outer D) = outer (expand A D) := by
  rw [expand,outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    paired_expand]
  rfl

namespace Corners.Chart

variable [DecidableEq Z] {F : SA Z} {D : Op Z} {I : Labels} (C : Chart F D I)
variable {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)

def wireTag (A : Matrix X Z ℂ) (i : I.Index) := expand A (C.tag i)

def wireRegister (A : Matrix X Z ℂ) := expand (paired A A) C.register

theorem wire_positive (A : Matrix X Z ℂ) : (C.wireRegister A).PosSemidef :=
  expand_pos _ C.register_positive

omit [Fintype X] in
theorem wire_hermitian (A : Matrix X Z ℂ) (i : I.Index) :
    (C.wireTag A i)ᴴ = C.wireTag A i := by
  rw [wireTag,expand_star,C.tag_herm]

include ha in
theorem wire_orthogonal (i j : I.Index) :
    trace (C.wireTag A i * C.wireTag A j) = if i = j then 1 else 0 := by
  rw [wireTag,wireTag,expand_mul ha,expand_trace ha,C.tag_trace]

def wireFrame (ha : Aᴴ * A = 1) : Frame (X × X) I.Index where
  vec i := pack (C.wireTag A i)
  orth i j := by rw [pack_trace,C.wire_hermitian,C.wire_orthogonal ha]

variable [DecidableEq X]

include ha in
theorem wire_projection :
    powerAt (C.wire_positive A) 0 = ∑ i, outer (C.wireTag A i) := by
  rw [powerAt_expand _ C.register_positive (paired_isometry ha) (show _ = C.wireRegister A from rfl),
    ← C.labelProjection_support.eq_powerAt C.register_positive]
  have he : C.labelProjection = ∑ i, outer (C.tag i) := by
    simp only [labelProjection,Frame.diagonal,Pi.one_apply,one_smul]
    rfl
  simp only [he,expand_sum,expand_outer,wireTag]

include ha in
theorem wireProjection_hull :
    pack (∑ i, outer (C.wireTag A i)) ∈ hull (positivePowers (C.wireRegister A)) := by
  rw [← C.wire_projection ha]
  exact powerAt_hull _ _

include ha in
theorem wire_decode (i : I.Index) :
    action (root (C.wireRegister A)) (C.wireTag A i) = expand A (C.central i) := by
  rw [wireRegister,root_expand C.register_positive (paired_isometry ha),wireTag,expanded_action,
    expand_pull ha,C.decode]

include ha in
theorem wire_encode (i : I.Index) :
    action (powerAt (C.wire_positive A) (-(1/2))) (expand A (C.central i)) = C.wireTag A i := by
  rw [powerAt_expand _ C.register_positive (paired_isometry ha) (show _ = C.wireRegister A from rfl),
    expanded_action,expand_pull ha,C.encode]
  rfl

include ha in
theorem wire_copy (i j k : I.Index) :
    trace (C.wireTag A i * C.wireTag A j *
      action (root (C.wireRegister A)) (C.wireTag A k)) =
      if i = j ∧ j = k then 1 else 0 := by
  rw [C.wire_decode ha,wireTag,wireTag,expand_mul ha,expand_mul ha,expand_trace ha,← C.decode]
  exact C.cyclic_copy i j k

include ha in
theorem wire_uniform :
    action (powerAt (C.wire_positive A) (-(1/2))) (1 : Op X) = ∑ i, C.wireTag A i := by
  have he : expand Aᴴ (1 : Op X) = 1 := by
    rw [expand,Matrix.mul_one,Matrix.conjTranspose_conjTranspose,ha]
  rw [powerAt_expand _ C.register_positive (paired_isometry ha) (show _ = C.wireRegister A from rfl),
    expanded_action,he,C.uniform,expand_sum]
  rfl

end Corners.Chart
end Holant.Channel