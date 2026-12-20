import Holant.ClassicalUniformCenterProduct

/-! Fusing a complete family of orthogonal projection lines with itself
returns the same line span. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (Q : I → Op X)

omit [DecidableEq I] in
theorem fuse_same_sectors (sectors : Sectors Q) :
    Link.fuse ((∑ i,Channel.outer (Q i)) ⊗ₖ (∑ i,Channel.outer (Q i))) =
      ∑ i,Channel.outer (Q i) := by
  rw [fuse_outer_products]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [sectors.idem]
  · intro j _ different
    rw [sectors.orth i j (Ne.symm different)]
    simp [Channel.outer]
  · intro absent
    exact (absent (Finset.mem_univ i)).elim

theorem productRange_same_of_fuse (P : Op (X × X))
    (positive : P.PosSemidef) (idempotent : P * P = P)
    (fused : Link.fuse (P ⊗ₖ P) = P) : productRange P P = P := by
  have gram : Link.fuse (P ⊗ₖ P) * (Link.fuse (P ⊗ₖ P))ᴴ = P := by
    rw [fused,positive.isHermitian.eq,idempotent]
  have same : powerAt (Matrix.posSemidef_self_mul_conjTranspose (Link.fuse (P ⊗ₖ P))) 0 =
      powerAt positive 0 := History.power_eq _ _ gram 0
  have support : SupportOf P P :=
    ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  exact same.trans (support.eq_powerAt positive).symm

end Holant.Pauli.History
