import Holant.ClassicalUniformCenterProductCorner

/-! Orthogonal trace-one line projections form an orthonormal frame
after vectorization. Their outer products therefore form a center
projection in the ambient matrix space. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional.Sectors
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {Q : I → Op X} (sectors : Sectors Q) (traceOne : ∀ i,Matrix.trace (Q i) = 1)

def outerFrame : Channel.Frame (X × X) I where
  vec i := pack (Q i)
  orth i j := by
    rw [pack_trace,sectors.adj]
    by_cases same : i = j
    · subst j
      rw [sectors.idem,traceOne]
      simp
    · rw [sectors.orth _ _ same,Matrix.trace_zero]
      simp [same]

include sectors traceOne in
omit [DecidableEq X] [Fintype I] in
theorem outer_sectors : Sectors (fun i => Channel.outer (Q i)) := by
  let F := outerFrame sectors traceOne
  have eq (i : I) : Channel.outer (Q i) = F.unit i i := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [eq,F.unit_star]
  · intro i
    rw [eq,F.unit_mul]
    simp
  · intro i j ne
    rw [eq,eq,F.unit_mul]
    simp [ne]
  · intro i zero
    have trace := F.unit_trace i i
    rw [← eq,zero,Matrix.trace_zero] at trace
    simp at trace

include sectors traceOne in
omit [DecidableEq X] in
theorem outer_span_positive : (∑ i,Channel.outer (Q i)).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => (outer_sectors sectors traceOne).positive i)

include sectors traceOne in
omit [DecidableEq X] in
theorem outer_span_idempotent :
    (∑ i,Channel.outer (Q i)) * (∑ i,Channel.outer (Q i)) = ∑ i,Channel.outer (Q i) :=
  (outer_sectors sectors traceOne).sum_idem

include traceOne in
omit [DecidableEq X] [DecidableEq I] in
theorem sum_trace : Matrix.trace (∑ i,Q i) = (Fintype.card I : ℂ) := by
  simp [Matrix.trace_sum,traceOne]

include sectors traceOne in
omit [DecidableEq X] [DecidableEq I] in
theorem outer_sum_square :
    Channel.outer (∑ i,Q i) * Channel.outer (∑ i,Q i) =
      (Fintype.card I : ℂ) • Channel.outer (∑ i,Q i) := by
  rw [Channel.outer,Matrix.vecMulVec_mul_vecMulVec,Channel.pack_trace,
    sectors.sum_star,sectors.sum_idem,sum_trace traceOne]
  ext i j
  simp [Matrix.vecMulVec_apply,mul_left_comm]

variable [Nonempty I]

def scalarCorner : Op (X × X) :=
  (Fintype.card I : ℂ)⁻¹ • Channel.outer (∑ i,Q i)

omit [DecidableEq X] [DecidableEq I] [Nonempty I] in
theorem scalarCorner_positive : (scalarCorner (Q := Q)).PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card I)))

include sectors traceOne in
omit [DecidableEq X] [DecidableEq I] in
theorem scalarCorner_idempotent : scalarCorner (Q := Q) * scalarCorner (Q := Q) = scalarCorner (Q := Q) := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold scalarCorner
  rw [Matrix.smul_mul,Matrix.mul_smul,sectors.outer_sum_square traceOne,smul_smul,smul_smul]
  simp [live]

omit [DecidableEq I] in
theorem scalarCorner_scale_nonzero : (Fintype.card I : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end Holant.Pauli.Conditional.Sectors

namespace Holant.Pauli.UniformCenter
open Matrix Channel Conditional History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {Q : I → Op X} (sectors : Sectors Q) (traceOne : ∀ i,Matrix.trace (Q i) = 1)
  (c : ℂ)

def cornerState (Q : I → Op X) (weight : ℂ) (complete : Bool) : Op (X × X) :=
  if complete then ∑ i,Channel.outer (Q i)
  else weight • Channel.outer (∑ i,Q i)

include sectors traceOne in
theorem productRange_corner_state (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (∑ i,Q i)).PosSemidef)
    (idempotent : (c • Channel.outer (∑ i,Q i)) * (c • Channel.outer (∑ i,Q i)) =
      c • Channel.outer (∑ i,Q i)) (a b : Bool) :
    productRange (cornerState Q c a) (cornerState Q c b) =
      cornerState Q c (a || b) := by
  cases a <;> cases b
  · simpa [cornerState] using productRange_corner_self (∑ i,Q i) c nonzero
      sectors.sum_idem positive idempotent
  · simpa [cornerState] using productRange_corner_left Q (∑ i,Q i) c nonzero
      sectors.sum_fix (sectors.outer_span_positive traceOne) (sectors.outer_span_idempotent traceOne)
  · simpa [cornerState] using productRange_corner_right Q (∑ i,Q i) c nonzero
      sectors.fix_sum (sectors.outer_span_positive traceOne) (sectors.outer_span_idempotent traceOne)
  · apply productRange_same_of_fuse _ (sectors.outer_span_positive traceOne)
      (sectors.outer_span_idempotent traceOne)
    exact fuse_same_sectors Q sectors

include sectors traceOne in
/-- The canonical scalar normalization is the inverse number of
trace-one packet lines in the selected block. -/
theorem productRange_corner_state_normalized [Nonempty I] (a b : Bool) :
    productRange (cornerState Q (Fintype.card I : ℂ)⁻¹ a)
      (cornerState Q (Fintype.card I : ℂ)⁻¹ b) =
      cornerState Q (Fintype.card I : ℂ)⁻¹ (a || b) := by
  apply productRange_corner_state sectors traceOne
    (Fintype.card I : ℂ)⁻¹ Conditional.Sectors.scalarCorner_scale_nonzero
  · exact Conditional.Sectors.scalarCorner_positive (Q := Q)
  · exact sectors.scalarCorner_idempotent traceOne

end Holant.Pauli.UniformCenter
