import Holant.ClassicalUniformPrefixSpectatorFilter
import Holant.ClassicalUniformPrefixSingletonShape
import Holant.ClassicalUniformPrefixBlockRestriction

/-! Restrict the matched return to the two physical matrix spaces.
A saturated prefix leaves just one sector on the first matrix space. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing Change
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C D J G H : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype J] [Fintype G] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq J] [DecidableEq G] [DecidableEq H]
  (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
  (W : Matrix Z (G × H) ℂ)

open History MatchedSpace

private theorem expansion_ne_zero {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    {L : Matrix I K ℂ} (iso : Lᴴ * L = 1) {T : Op K} (live : T ≠ 0) :
    expand L T ≠ 0 := by
  intro zero
  have h := congrArg (expand Lᴴ) zero
  rw [expand_pull iso] at h
  exact live (by simpa [Channel.expand] using h)

omit [Fintype J] [DecidableEq A] [DecidableEq C] in
theorem spectator_iso {L : Matrix (A × C) J ℂ} (iso : Lᴴ * L = 1) :
    (spectatorEmbedding L)ᴴ * spectatorEmbedding L = 1 := by
  rw [spectatorEmbedding,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    paired_isometry iso]
  rfl

variable [Nonempty A] [Nonempty B] [Nonempty D]

omit [DecidableEq Y] in
theorem branch_full_of_saturated
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (L : Matrix (A × C) J ℂ) (iso : Lᴴ * L = 1)
    (R : Op J) (sat : (right (expand L R)).rank = Fintype.card A * Fintype.card J)
    (T : Op (J × J)) (live : T ≠ 0)
    (model : Option (Blocks (X × X) (Y × Y)))
    (M : Op ((X × X) × (Y × Y))) (positive : M.PosSemidef)
    (rho : branchRho model = (trace M)⁻¹ • M)
    (embedding : M = expand (lift U ⊗ₖ lift V) (expand (spectatorEmbedding L) T)) :
    branchBlockSpan model = scalarSlotCenter U := by
  have h := Slot.Hilbert.iso hu
  have g := Slot.Hilbert.iso hv
  have isoPair : (lift U ⊗ₖ lift V)ᴴ * (lift U ⊗ₖ lift V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,g,Matrix.one_kronecker_one]
  have nonzero : M ≠ 0 := by
    rw [embedding]
    exact expansion_ne_zero isoPair (expansion_ne_zero (spectator_iso iso) live)
  obtain ⟨N,e,eq,lines⟩ := branch_restricted_blocks (lift U) (lift V) model M
    (expand (spectatorEmbedding L) T) h g positive nonzero rho (c:=1) (by simpa using embedding)
  have only := spectator_blocks L R sat N T eq
  have occupied := (block_nonempty N).map e
  apply branch_full_input U model hu occupied
  intro i
  rw [← e.apply_symm_apply i,← lines,only,Channel.expand,Matrix.mul_one]
  rfl

end Holant.Pauli.Slot.Hilbert
