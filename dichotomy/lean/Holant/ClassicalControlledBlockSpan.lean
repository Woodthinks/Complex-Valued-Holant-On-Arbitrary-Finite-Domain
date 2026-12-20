import Holant.ClassicalControlledMatchedTest
import Holant.ClassicalRegister
import Holant.ClassicalUniformCenterOuter

/-! The Gram of the common block copy has exactly the vectorized
KMS block projections as its range. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Conditional
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (Q : I → Op X) (sectors : Sectors Q)

omit [Fintype X] [DecidableEq X] [DecidableEq I] in
theorem block_copy_network :
    network (Register.control Q Q) = ∑ i,Matrix.vecMulVec (pack (Q i)) (pack (Q i)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [network,Register.control,Matrix.of_apply,Matrix.sum_apply]
  rfl

omit [DecidableEq X] [DecidableEq I] in
theorem block_copy_action (v : X × X → ℂ) :
    network (Register.control Q Q) *ᵥ v = ∑ i,(pack (Q i) ⬝ᵥ v) • pack (Q i) := by
  rw [block_copy_network]
  funext x
  simp only [Matrix.mulVec,Matrix.sum_apply,Matrix.vecMulVec_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring

include sectors in
omit [DecidableEq X] [Fintype I] in
theorem block_copy_dot (i j : I) :
    pack (Q j) ⬝ᵥ star (pack (Q i)) = if i = j then trace (Q i) else 0 := by
  rw [dotProduct_comm,pack_trace,sectors.adj]
  by_cases same : i = j
  · subst j
    rw [sectors.idem]
    simp
  · rw [sectors.orth i j same,Matrix.trace_zero]
    simp [same]

include sectors in
omit [DecidableEq X] in
theorem block_copy_range :
    LinearMap.range (network (Register.control Q Q)).mulVecLin =
      Submodule.span ℂ (Set.range (fun i => pack (Q i))) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,block_copy_action]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have live : trace (Q i) ≠ 0 :=
      mt (sectors.positive i).trace_eq_zero_iff.mp (sectors.live i)
    refine ⟨(trace (Q i))⁻¹ • star (pack (Q i)),?_⟩
    rw [Matrix.mulVecLin_apply,block_copy_action]
    simp [dotProduct_smul,block_copy_dot Q sectors,live]

include sectors in
omit [DecidableEq X] in
theorem outer_span_range (traceOne : ∀ i,trace (Q i) = 1) :
    LinearMap.range (∑ i,outer (Q i)).mulVecLin =
      Submodule.span ℂ (Set.range (fun i => pack (Q i))) := by
  let F := sectors.outerFrame traceOne
  have matrix : (∑ i,outer (Q i)) = F.columnsMatrix * F.columnsMatrixᴴ := by
    rw [F.projector]
    simp [Frame.diagonal,F,Conditional.Sectors.outerFrame,Frame.unit,Channel.outer]
  rw [matrix,gram_image]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have action : F.columnsMatrix *ᵥ v = ∑ i,v i • pack (Q i) := by
      funext x
      simp [Frame.columnsMatrix,F,Conditional.Sectors.outerFrame,Matrix.mulVec,dotProduct,mul_comm]
    rw [Matrix.mulVecLin_apply,action]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    funext x
    simp [Frame.columnsMatrix,F,Conditional.Sectors.outerFrame]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
theorem branchBlockSpan_range (model : Option (Channel.Blocks X Y)) :
    LinearMap.range (branchBlockSpan model).mulVecLin =
      Submodule.span ℂ (Set.range (fun i => pack (branchLine model i))) := by
  rw [branchBlockSpan,Change.power_range,gram_image]
  exact block_copy_range (branchLine model) (branchLine_sectors model)

omit [DecidableEq X] in
/-- Hermitian idempotents with the same image are the same orthogonal
projection, independently of the bases used to describe that image. -/
theorem orthogonalProjection_eq_of_range {P Q : Op X}
    (pHerm : Pᴴ = P) (qHerm : Qᴴ = Q) (pIdem : P * P = P) (qIdem : Q * Q = Q)
    (same : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q := by
  have absorb {A B : Op X} (idem : A * A = A)
      (included : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) : A * B = B := by
    apply Matrix.mulVec_injective
    funext v
    have member : B *ᵥ v ∈ LinearMap.range A.mulVecLin := included ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := member
    rw [Matrix.mulVecLin_apply] at hw
    rw [← Matrix.mulVec_mulVec,← hw,Matrix.mulVec_mulVec,idem]
  have pq : P * Q = Q := absorb pIdem same.ge
  have qp : Q * P = P := absorb qIdem same.le
  have adj := congrArg Matrix.conjTranspose pq
  rw [Matrix.conjTranspose_mul,pHerm,qHerm] at adj
  exact qp.symm.trans adj

omit [DecidableEq Y] in
/-- This converts a geometric description of the block span into an
exact branch equality, which is what the RPR stage requires. -/
theorem branchBlockSpan_eq_of_range (model : Option (Channel.Blocks X Y)) (P : Op (X × X))
    (hermitian : Pᴴ = P) (idempotent : P * P = P)
    (range : LinearMap.range P.mulVecLin =
      Submodule.span ℂ (Set.range (fun i => pack (branchLine model i)))) :
    branchBlockSpan model = P := by
  refine orthogonalProjection_eq_of_range (P := branchBlockSpan model)
    (powerAt_pos _ 0).isHermitian.eq hermitian ?_ idempotent ?_
  · unfold branchBlockSpan
    rw [powerAt_mul,zero_add]
  · exact (branchBlockSpan_range model).trans range.symm

omit [DecidableEq Y] in
/-- A branch with one distinct KMS block has the line of that block
as its exact RPR input, irrespective of its rank. -/
theorem branchBlockSpan_single (model : Option (Channel.Blocks X Y)) (Q : Op X)
    (inhabited : Nonempty (Fin (branchCount model)))
    (only : ∀ i,branchLine model i = Q) :
    branchBlockSpan model = Route.line (pack Q) := by
  refine orthogonalProjection_eq_of_range (P := branchBlockSpan model)
    (powerAt_pos _ 0).isHermitian.eq (Route.line_pos _).isHermitian.eq ?_ (Route.line_idem _) ?_
  · unfold branchBlockSpan
    rw [powerAt_mul,zero_add]
  · rw [branchBlockSpan_range]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      dsimp only
      rw [only i]
      exact (Route.line_image _ _).mpr ⟨1,by simp⟩
    · rintro _ member
      obtain ⟨c,rfl⟩ := (Route.line_image _ _).mp member
      obtain ⟨i⟩ := inhabited
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i,congrArg pack (only i)⟩

end Holant.Pauli.History
