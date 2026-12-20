import Holant.ClassicalUniformPrefixGram
import Holant.ClassicalControlledGram

/-! The supported Gram on an arbitrary fixed prefix is a physical
history gate and equals the intrinsic compressed Gram. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel Cook.Directed History
open scoped Classical Kronecker MatrixOrder ComplexOrder

theorem weave_joint_inclusion {X Y A : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] (V : Matrix Y A ℂ) :
    (paired ((1 : Op X) ⊗ₖ V) ((1 : Op X) ⊗ₖ V)).submatrix
        (Mixing.weave X X Y Y) (Mixing.weave X X A A) =
      (1 : Op (X × X)) ⊗ₖ paired V V := by
  ext ⟨⟨x,x'⟩,⟨y,y'⟩⟩ ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  simp only [Channel.paired,Matrix.submatrix_apply,Mixing.weave,Mixing.across,
    Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply,Matrix.kronecker_apply,Matrix.transpose_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

variable {I C D : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ i,DecidableEq (B i)] {f : Config B → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D (B j)) (Q : Placement C D (Slice B W.s))
  (T : Placement C D (B W.i))

include H in
theorem middle_filtered_support_has (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (densityGate : h.Has ((P.pair Q).pair T) W.density) :
    h.Has (Physical.matrices (P.pair Q))
      (expand (paired (K.jointInclusion (j := j)) (K.jointInclusion (j := j)))
        (powerAt (History.positivity (W.middleDensity K)
          (root (K.jointDensity (j := j)))⁻¹) 0)) := by
  let inverse := powerAt (left_pos (reduced_psd f W.three)) (-(1/2))
  have inverseGate : h.Has (P.pair Q) inverse :=
    densityGate.left.power H (left_pos (reduced_psd f W.three)) (-(1/2))
  have hermitian : inverseᴴ = inverse :=
    (powerAt_pos (left_pos (reduced_psd f W.three)) (-(1/2))).isHermitian.eq
  have filteredGate := densityGate.filtered H (reduced_psd f W.three).isHermitian inverseGate hermitian
  have supportGate := filteredGate.power H (History.positivity W.density inverse) 0
  rw [W.filtered_middle_support K nontrivial independent] at supportGate
  exact supportGate

end Holant.Pauli.Change.PrefixWindow
