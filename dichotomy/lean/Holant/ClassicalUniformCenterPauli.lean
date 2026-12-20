import Holant.ClassicalUniformCenter
import Holant.ClassicalLineRead
import Holant.ClassicalEigen

/-! The diagonal Pauli algebra is represented by the span projection
of the vectorized rank-one line projectors. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] (T : Projective X G)

theorem outer_smul {Y : Type} [Fintype Y] (c : ℂ) (M : Op Y) :
    Channel.outer (c • M) = (c * star c) • Channel.outer M := by
  ext ⟨a,b⟩ ⟨c',d⟩
  change c * M a b * star (c * M c' d) = c * star c * (M a b * star (M c' d))
  simp only [star_mul']
  ring

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem rearrange_outer_outer (M : Op X) :
    rearrange (Channel.outer (Channel.outer M)) = Channel.outer (Channel.paired M M) := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  change (M a b * star (M c d)) * star (M e f * star (M g h)) =
    (M a b * star (M e f)) * star (M c d * star (M g h))
  simp only [star_mul',star_star]
  ring

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem rearrange_sum {I : Type} [Fintype I] (P : I → Op (HH (X := X))) :
    rearrange (∑ i,P i) = ∑ i,rearrange (P i) := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  simp [rearrange,Matrix.sum_apply]

omit [Nonempty X] in
/-- Conjugation by a projective Pauli representative is diagonal on
every Pauli line, with the commutator character as its eigenvalue. -/
theorem conjugation_line (a b : G) :
    T.U a * T.U b * (T.U a)ᴴ = T.commutator a b • T.U b := by
  rw [T.swap a b,Matrix.smul_mul,Matrix.mul_assoc,mul_eq_one_comm.mp (T.unit a),Matrix.mul_one]

omit [Nonempty X] in
theorem paired_line (a b : G) :
    Channel.paired (T.U a) (T.U a) *ᵥ pack (T.U b) =
      T.commutator a b • pack (T.U b) := by
  rw [Channel.paired_action,conjugation_line T]
  exact map_smul _ _ _

theorem lineProjector_vector (a b : G) :
    T.lineProjector a *ᵥ T.readerFrame.vec b =
      if a = b then T.readerFrame.vec b else 0 := by
  rw [T.line_unit,Channel.Frame.unit,Matrix.vecMulVec_mulVec,T.readerFrame.orth]
  by_cases same : a = b <;> simp [same]

theorem paired_reader_vector (a b : G) :
    Channel.paired (T.U a) (T.U a) *ᵥ T.readerFrame.vec b =
      T.commutator a b • T.readerFrame.vec b := by
  change Channel.paired (T.U a) (T.U a) *ᵥ (Projective.scale X • pack (T.U b)) = _
  rw [Matrix.mulVec_smul,paired_line T,smul_comm]
  rfl

theorem commutator_unit (a b : G) :
    star (T.commutator a b) * T.commutator a b = 1 := by
  have nonzero : T.readerFrame.vec b ≠ 0 := by
    intro zero
    have norm := T.readerFrame.orth b b
    simp [zero] at norm
  exact Projective.modulus (Channel.paired_isometry (T.unit a)) nonzero (paired_reader_vector T a b)

theorem commutator_star (a b : G) :
    star (T.commutator a b) = (T.commutator a b)⁻¹ := by
  apply mul_right_cancel₀ (T.comm_ne a b)
  rw [commutator_unit T,inv_mul_cancel₀ (T.comm_ne a b)]

theorem commutator_orthogonal (b c : G) :
    (∑ a,T.commutator a b * star (T.commutator a c)) =
      if b = c then (Fintype.card G : ℂ) else 0 := by
  have sumEq : (∑ a,T.commutator a b * star (T.commutator a c)) =
      ∑ a,T.commutator a (b-c) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [commutator_star T,← div_eq_mul_inv]
    exact (T.chars.sub a b c).symm
  rw [sumEq]
  by_cases same : b = c
  · subst c
    have hzero (a : G) : T.commutator a 0 = 1 := T.chars.zero a
    simp [hzero]
  · rw [ite_eq_right same]
    exact T.chars.orthogonal (sub_ne_zero.mpr same)

theorem commutator_sum (b : G) :
    (∑ a,T.commutator a b) = if b = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases zero : b = 0
  · subst b
    have hzero (a : G) : T.commutator a 0 = 1 := T.chars.zero a
    simp [hzero]
  · rw [ite_eq_right zero]
    exact T.chars.orthogonal zero

omit [AddCommGroup G] in
private theorem outer_sum_expand {Y : Type} [Fintype Y] (Q : G → Op Y) (d : G → ℂ) :
    Channel.outer (∑ i,d i • Q i) =
      ∑ i,∑ j,(d i * star (d j)) • Matrix.vecMulVec (pack (Q i)) (star (pack (Q j))) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  change (∑ i,d i • Q i) x y * star ((∑ j,d j • Q j) z w) = _
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_sum,star_mul',Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change d i * Q i x y * (star (d j) * star (Q j z w)) =
    d i * star (d j) * (Q i x y * star (Q j z w))
  ring

/-- Character orthogonality preserves the outer span of any family of
matrices, including a physically embedded packet. -/
theorem character_outer_sum {Y : Type} [Fintype Y] (Q : G → Op Y) :
    (∑ a,Channel.outer (∑ b,T.commutator a b • Q b)) =
      (Fintype.card G : ℂ) • ∑ b,Channel.outer (Q b) := by
  let cross (b c : G) : Op (Y × Y) := Matrix.vecMulVec (pack (Q b)) (star (pack (Q c)))
  have expand (a : G) : Channel.outer (∑ b,T.commutator a b • Q b) =
      ∑ b,∑ c,(T.commutator a b * star (T.commutator a c)) • cross b c := by
    exact outer_sum_expand Q (T.commutator a)
  simp only [expand,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  have grouped : (∑ c,∑ a,(T.commutator a b * star (T.commutator a c)) • cross b c) =
      ∑ c,(∑ a,T.commutator a b * star (T.commutator a c)) • cross b c := by
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_smul]
  rw [grouped]
  simp only [commutator_orthogonal T]
  rw [Finset.sum_eq_single b]
  · simp [cross,Channel.outer]
  · intro c _ ne
    simp [Ne.symm ne]
  · intro absent
    exact (absent (Finset.mem_univ b)).elim

/-- The Pauli conjugation operators are diagonal in the line frame. -/
theorem paired_spectral (a : G) :
    Channel.paired (T.U a) (T.U a) =
      ∑ b,T.commutator a b • T.lineProjector b := by
  let F := T.readerFrame
  have action (b : G) :
      (∑ j,T.commutator a j • T.lineProjector j) *ᵥ F.vec b =
        T.commutator a b • F.vec b := by
    unfold F
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,lineProjector_vector]
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ ne
      simp [ne]
    · intro absent
      exact (absent (Finset.mem_univ b)).elim
  have columns : Channel.paired (T.U a) (T.U a) * F.columnsMatrix =
      (∑ b,T.commutator a b • T.lineProjector b) * F.columnsMatrix := by
    ext x b
    change (Channel.paired (T.U a) (T.U a) *ᵥ F.vec b) x =
      ((∑ j,T.commutator a j • T.lineProjector j) *ᵥ F.vec b) x
    rw [paired_reader_vector T,action]
  calc
    _ = (Channel.paired (T.U a) (T.U a) * F.columnsMatrix) * F.columnsMatrixᴴ := by
      rw [Matrix.mul_assoc,T.complete_columns,Matrix.mul_one]
    _ = ((∑ b,T.commutator a b • T.lineProjector b) * F.columnsMatrix) * F.columnsMatrixᴴ := by rw [columns]
    _ = _ := by rw [Matrix.mul_assoc,T.complete_columns,Matrix.mul_one]

def pauliFrame : Channel.Frame (HH (X := X)) G where
  vec i := pack (T.lineProjector i)
  orth i j := by
    rw [pack_trace,T.line_resolution.adj]
    by_cases same : i = j
    · subst j
      rw [T.line_resolution.idem,T.line_unit,Channel.Frame.unit_trace]
    · rw [T.line_resolution.orth _ _ same,Matrix.trace_zero]
      simp [same]

def pauliSpan : Op (HH (X := X)) := ∑ i,Channel.outer (T.lineProjector i)

omit [Nonempty X] in
theorem pauliSpan_rearrange :
    rearrange (pauliSpan T) =
      ((Fintype.card X : ℂ)⁻¹ * star ((Fintype.card X : ℂ)⁻¹)) •
        ∑ i,Channel.outer (Channel.paired (T.U i) (T.U i)) := by
  rw [pauliSpan,rearrange_sum]
  simp only [Projective.lineProjector,outer_smul,rearrange_smul,rearrange_outer_outer,
    Finset.smul_sum]

theorem pauliSpan_eq_frame : pauliSpan T = ∑ i,(pauliFrame T).unit i i := by
  rfl

theorem outer_paired_spectral (a : G) :
    Channel.outer (Channel.paired (T.U a) (T.U a)) =
      ∑ b,∑ c,(T.commutator a b * star (T.commutator a c)) • (pauliFrame T).unit b c := by
  rw [paired_spectral T a]
  exact outer_sum_expand T.lineProjector (T.commutator a)

theorem paired_outer_sum :
    (∑ a,Channel.outer (Channel.paired (T.U a) (T.U a))) =
      (Fintype.card G : ℂ) • pauliSpan T := by
  simp only [paired_spectral T]
  exact character_outer_sum T T.lineProjector

theorem pauliSpan_rearrange_fixed : rearrange (pauliSpan T) = pauliSpan T := by
  rw [pauliSpan_rearrange,paired_outer_sum,smul_smul]
  have cardinal : ((Fintype.card X : ℂ)⁻¹ * star ((Fintype.card X : ℂ)⁻¹)) *
      (Fintype.card G : ℂ) = 1 := by
    have nonzero : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [T.cardinality,Nat.cast_pow,pow_two]
    simp [nonzero,mul_assoc,mul_comm]
  rw [cardinal,one_smul]

theorem pauliFrame_sectors : Conditional.Sectors (fun i => (pauliFrame T).unit i i) where
  adj i := (pauliFrame T).unit_star i i
  idem i := by simpa using (pauliFrame T).unit_mul i i i i
  orth i j ne := by simpa [ne] using (pauliFrame T).unit_mul i i j j
  live i := by
    intro zero
    have traceOne := (pauliFrame T).unit_trace i i
    rw [zero,Matrix.trace_zero] at traceOne
    simp at traceOne

theorem pauliSpan_positive : (pauliSpan T).PosSemidef := by
  rw [pauliSpan_eq_frame]
  exact Matrix.posSemidef_sum _ (fun i _ => (pauliFrame_sectors T).positive i)

theorem pauliSpan_idempotent : pauliSpan T * pauliSpan T = pauliSpan T := by
  rw [pauliSpan_eq_frame]
  exact (pauliFrame_sectors T).sum_idem

theorem center_pauli_of_eigen {c : ℂ} (nonzero : c ≠ 0)
    (eigen : rearrange (pauliSpan T) = c • pauliSpan T) :
    center (pauliSpan T) (pauliSpan_positive T) = pauliSpan T :=
  center_of_rearrange_scalar (pauliSpan_positive T) (pauliSpan_idempotent T) nonzero eigen

theorem center_pauli : center (pauliSpan T) (pauliSpan_positive T) = pauliSpan T :=
  center_pauli_of_eigen T one_ne_zero (by simpa using pauliSpan_rearrange_fixed T)

end Holant.Pauli.UniformCenter
