import Holant.ChannelEdge

/-!
# A transfer on one full label

The restriction to a block is described by its isometry, yet the
constructed array only inserts decoded copies of a common label. The
support and its virtual matrix are related by the same isometry on both
wires. Taking adjoints and forming a Gram matrix commute with this encoding.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Corners
open scoped Kronecker

def selectedTransfer (P : Op X) (M : Op (X × X)) := expand (P ⊗ₖ P) (shuffle M)

theorem matrixAt_restrict [DecidableEq X] [DecidableEq Z] (A : Matrix X Z ℂ)
    (T : Op X →ₗ[ℂ] Op X) :
    matrixAt pack (restrictMap A T) = expand (paired Aᴴ Aᴴ) (matrixAt pack T) := by
  apply action_injective
  intro D
  rw [action_matrixAt,expanded_action,Matrix.conjTranspose_conjTranspose,action_matrixAt,
    restrictMap_apply,expand,expand,Matrix.conjTranspose_conjTranspose]

theorem shuffle_matrixAt [DecidableEq X] (T : Op X →ₗ[ℂ] Op X) :
    shuffle (matrixAt pack T) = rearrange T := by
  rw [← diagramMatrix_bend]
  rfl

theorem pull_transfer [DecidableEq X] [DecidableEq Z] (A : Matrix X Z ℂ)
    (T : Op X →ₗ[ℂ] Op X) :
    rearrange (restrictMap A T) = expand ((A ⊗ₖ A)ᴴ) (rearrange T) := by
  rw [← shuffle_matrixAt,matrixAt_restrict,shuffle_expand,shuffle_matrixAt,
    Matrix.conjTranspose_kronecker]

variable [DecidableEq X] [DecidableEq Z]
variable {A : Matrix X Z ℂ}

theorem selected_eq (A : Matrix X Z ℂ) (T : Op X →ₗ[ℂ] Op X) :
    selectedTransfer (A * Aᴴ) (matrixAt pack T) =
      expand (A ⊗ₖ A) (rearrange (restrictMap A T)) := by
  rw [selectedTransfer,shuffle_matrixAt,pull_transfer,expand_comp,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]

omit [DecidableEq X] in
theorem selected_expand {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1) (P : Op Z) (M : Op (Z × Z)) :
    selectedTransfer (expand A P) (expand (paired A A) M) =
      expand (A ⊗ₖ A) (selectedTransfer P M) := by
  rw [selectedTransfer,shuffle_expand,expand_comp,selectedTransfer,expand_comp,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [expand,Matrix.mul_assoc,ha,Matrix.mul_one]

omit [DecidableEq X] in
theorem gram_expand (ha : Aᴴ * A = 1) (M : Op (Z × Z)) :
    (expand (A ⊗ₖ A) M)ᴴ * expand (A ⊗ₖ A) M = expand (A ⊗ₖ A) (Mᴴ * M) := by
  rw [expand_star,expand_mul (square_isometry ha)]

variable [DecidableEq Y] [DecidableEq L]
variable {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

namespace Compression

omit [DecidableEq X] [DecidableEq Y] in
theorem ambient_isometry (c : Compression V W A B) {I : Labels}
    (C : Chart (fixed c.active) (sigma W) I) (i : I.Index) :
    (A * C.blockBasis i)ᴴ * (A * C.blockBasis i) = 1 := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,c.first,
    Matrix.one_mul,C.block_isometry]

omit [DecidableEq Y] in
theorem ambient_support (c : Compression V W A B) {I : Labels}
    (C : Chart (fixed c.active) (sigma W) I) (i : I.Index) :
    action (root (C.wireRegister A)) (C.wireTag A i) =
      (A * C.blockBasis i) * (A * C.blockBasis i)ᴴ := by
  rw [C.wire_decode c.first,expand,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc A (C.blockBasis i),C.block_space]

theorem ambient_transfer (c : Compression V W A B) {I : Labels}
    (C : Chart (fixed c.active) (sigma W) I) {n : ℕ} (hn : 0 < n) (i : I.Index) :
    selectedTransfer (action (root (C.wireRegister A)) (C.wireTag A i)) (returnMatrix V ^ n) =
      expand ((A * C.blockBasis i) ⊗ₖ (A * C.blockBasis i)) (C.blockTransfer i n) := by
  rw [C.wire_decode c.first,c.positive_return hn,selected_expand c.first,← C.block_space,selected_eq,
    expand_comp,← Matrix.mul_kronecker_mul]
  rfl

end Compression
end Holant.Channel