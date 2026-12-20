import Holant.ResidueTerminalJointRelation
import Holant.ResidueTerminalGaugePull
import Holant.MachineTerminalRenamedSlotGauge

/-! Deleting singleton padding preserves the same gauge on coefficients
and on both directed slot maps. The construction is independent of the
graph and the choice of terminal word. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
  {A : I → Type} {B : J → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)] {d : ℕ}
  (axis : J ≃ I) (cell : ∀ j,B j ≃ A (axis j))
  (words : Word B ≃ Word A)
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)

local notation "s" => (paddedShape number (nativeSize bound))
local notation "e" => (paddedWordEquiv number bound)


variable {D L : Type} [Fintype D] (read : ShapeWord (paddedShape number (nativeSize bound)) ≃ L)
  {P : Matrix D D K} {Q : Fin d → Matrix (D × D) (D × D) K}
  (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)
  (Y : Matrix D L K) (Z : Matrix L D K)

local notation "pu" => (U.submatrix id (e).symm)
local notation "pv" => (V.submatrix (e).symm id)
local notation "su" => (Y.submatrix id read)
local notation "sv" => (Z.submatrix read id)
local notation "a₀" => (U.submatrix id words)
local notation "b₀" => (V.submatrix words id)
local notation "a₁" => (Y.submatrix id (words.trans ((e).trans read)))
local notation "b₁" => (Z.submatrix (words.trans ((e).trans read)) id)

omit [DecidableEq I] in
theorem unpad_joint_gauge (reads : ∀ x j,words x (axis j) = cell j (x j)) :
    ∀ (_physical : Fits P Q (shapeSlot s) pu pv) (_searched : Fits P Q (shapeSlot s) su sv)
    (_unit : ∀ j,(Fintype.card (Rest (ShapeLetter s) j) : K) ≠ 0)
    (_positive : ∀ i,0 < ((s) (number i)).val)
    (_padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (ShapeLetter s j))
    (c : K) (X W : ∀ i,Matrix (ShapeLetter s i) (ShapeLetter s i) K)
    (_hc : c ≠ 0) (_xz : ∀ i,X i * W i = 1) (_zx : ∀ i,W i * X i = 1)
    (_forward : sv * pu = c • kron X) (_backward : pv * su = c⁻¹ • kron W)
    (_slot : ∀ i (M : Matrix (ShapeLetter s i) (ShapeLetter s i) K),
      sv * (pu * slotMatrix (A := ShapeLetter s) i M * pv) * su = slotMatrix (A := ShapeLetter s) i (X i * M * W i)),
    ProductFrameRelation (J := J) (K := K) (D := D) B a₀ b₀ a₁ b₁ := by
  intro physical searched unit positive padding c X W hc xz zx forward backward slot
  unfold ProductFrameRelation
  let num := axis.toEmbedding.trans number
  let word := words.trans e
  let letters (i : J) := (cell i).trans (paddedLetter number bound (axis i))
  have coordinates (z : Word B) (i : J) : word z (num i) = letters i (z i) := by
    change nativeToPadded number bound (words z) (number (axis i)) = _
    rw [nativeToPadded_at,reads]
    rfl
  have absent (j : Fin d) (h : ∀ k,num k ≠ j) : Subsingleton (ShapeLetter s j) := by
    apply padding j
    intro k eq
    apply h (axis.symm k)
    change number (axis (axis.symm k)) = j
    rw [Equiv.apply_symm_apply,eq]
  have live := missingSlotScale_ne_zero number bound X W xz
  refine ⟨c * missingSlotScale number bound X,renamedRealGauge axis cell number bound X,
    renamedRealGauge axis cell number bound W,mul_ne_zero hc live,
    renamedRealGauge_inverse axis cell number bound X W xz,
    renamedRealGauge_inverse axis cell number bound W X zx,?_,?_,?_⟩
  · exact gaugePullLeft words e read forward (renamed_padded_gauge axis cell words reads number bound X)
  · have h := gaugePullRight words e read backward (renamed_padded_gauge axis cell words reads number bound W)
    rw [missingSlotScale_inv number bound X W xz,← mul_inv] at h
    exact h
  · intro i
    have hp : Fits P Q (shapeSlot s) ((a₀).submatrix id word.symm)
        ((b₀)ᵀᵀ.submatrix word.symm id) := by
      rw [Matrix.transpose_transpose,gaugePullPhysicalU words e,gaugePullPhysicalV words e]
      exact physical
    have hs : Fits P Q (shapeSlot s) ((a₁).submatrix id word.symm)
        ((b₁)ᵀᵀ.submatrix word.symm id) := by
      rw [Matrix.transpose_transpose,gaugePullSearchedU words e read,gaugePullSearchedV words e read]
      exact searched
    have eq := renamed_route_slot_gauge num letters word coordinates absent
      a₀ (b₀)ᵀ a₁ (b₁)ᵀ hp hs unit X W xz zx (by
        rw [Matrix.transpose_transpose,Matrix.transpose_transpose,
          gaugePullPhysicalU words e,gaugePullPhysicalV words e,
          gaugePullSearchedU words e read,gaugePullSearchedV words e read]
        exact slot) i (positive (axis i))
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at eq
    exact eq

end Holant.Oracle.Chart.JointFrame
