import Holant.ClassicalProjection
import Holant.SharedJoint

/-!
# Simultaneous spectral coordinates of all labelled marginals

The ordinary Gram test makes each pair of positive branches
proportional or orthogonal. In particular one orthonormal frame
diagonalizes the whole labelled family at the same time.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {X I A C D : Type} [Fintype X] [DecidableEq X] [Fintype I]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A} {Q : Placement C D X}
  {E : I → Op A} {M : I → Op X}

theorem disjoint_positive {U V : Op X} (hu : U.PosSemidef) (hv : V.PosSemidef)
    (h : trace (U * V) = 0) : U * V = 0 := by
  have he : root U * root V = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul,root_star,root_star,Matrix.mul_assoc,
      ← Matrix.mul_assoc (root U),root_sq hu,Matrix.trace_mul_comm,Matrix.mul_assoc,
      root_sq hv,h]
  calc
    _ = root U * (root U * root V) * root V := by
      rw [← Matrix.mul_assoc,root_sq hu,Matrix.mul_assoc,root_sq hv]
    _ = 0 := by rw [he,Matrix.mul_zero,Matrix.zero_mul]

theorem joint_spectrum (H : Physical S) (h : Sectors E)
    (hp : ∀ i, (M i).PosSemidef)
    (hg : (P.pair Q).Allows S (Register.control E M)) :
    ∃ (F : Frame X X) (w : I → X → ℂ), ∀ i, M i = F.diagonal (w i) := by
  have hc (i j : I) : Commute (M i) (M j) := by
    change M i * M j = M j * M i
    by_cases ht : trace (M i * M j) = 0
    · rw [disjoint_positive (hp i) (hp j) ht,disjoint_positive (hp j) (hp i)
        ((Matrix.trace_mul_comm _ _).trans ht)]
    obtain ⟨c,_,hc⟩ := projective_gram h hp (compare_test H hg hg) ht
    rw [hc,Matrix.mul_smul,Matrix.smul_mul]
  obtain ⟨U,r,hr⟩ := Channel.joint M (fun i => (hp i).isHermitian) hc
  exact ⟨Frame.columns U,fun i x => r i x,fun i =>
    (hr i).symm.trans (Frame.columns_diagonal U _).symm⟩

end Conditional

end Holant.Pauli

