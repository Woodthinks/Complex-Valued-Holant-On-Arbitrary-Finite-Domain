import Holant.ClassicalUniformPrefixSupport
import Holant.ClassicalUniformPrefixMarginal
import Holant.ClassicalUniformPrefixGram

/-! A support isometry of the old prefix marginal acts on every
extension, including the marginal with the next position attached. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq A] in
theorem left_support_compress {R : Op (X × Y)} (V : Matrix X A ℂ)
    (positive : R.PosSemidef) (fixes : (V * Vᴴ) * left R = left R) :
    expand (V ⊗ₖ (1 : Op Y)) (expand ((V ⊗ₖ (1 : Op Y))ᴴ) R) = R := by
  rw [expand_comp,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  obtain ⟨F,rfl⟩ := exists_choi positive
  have family : embed (V * Vᴴ) (1 : Op Y) F = F := by
    rw [left_choi] at fixes
    funext k
    rw [embed,Matrix.conjTranspose_one,Matrix.mul_one]
    exact projection_kraus F (V * Vᴴ) fixes k
  simpa only [Matrix.conjTranspose_one,Matrix.transpose_one,family] using
    expand_choi (V * Vᴴ) (1 : Op Y) F

theorem left_spectral_compression {R : Op (X × Y)} (positive : R.PosSemidef)
    (norm : trace R = 1) :
    ∃ (n : ℕ) (V : Matrix X (Fin n) ℂ) (T : Op (Fin n × Y)),
      0 < n ∧ Vᴴ * V = 1 ∧ T.PosSemidef ∧ (left T).PosDef ∧
      expand (V ⊗ₖ (1 : Op Y)) T = R ∧ expand V (left T) = left R ∧ (left R).rank = n := by
  obtain ⟨n,F,p,hp⟩ := Frame.spectral_frame (left_pos positive) ((left_trace R).trans norm)
  let V := F.columnsMatrix
  let D : Op (Fin n) := Matrix.diagonal p.mass
  have pos : D.PosDef := by
    unfold D
    rw [← F.compression]
    exact frame_positive F p
  have diag : expand V D = left R := (F.matrix_diagonal _).trans hp
  have iso : Vᴴ * V = 1 := F.isometry
  let T := expand ((V ⊗ₖ (1 : Op Y))ᴴ) R
  have fixed : V * Vᴴ * left R = left R := by
    rw [← diag,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,iso,Matrix.mul_one]
  have compressed := left_support_compress V positive fixed
  have density : left T = D := by
    unfold T
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,left_expand _ (by simp),
      ← diag,expand_pull iso]
  have size : (left R).rank = n := by
    rw [← hp,Pauli.MatchedSpace.frame_rank F _ (Pauli.MatchedSpace.mass_ne p),Fintype.card_fin]
  have nonempty : Nonempty (Fin n) := Pauli.amplitude_nonempty p
  refine ⟨n,V,T,by simpa using (Fintype.card_pos_iff.mpr nonempty),iso,expand_pos _ positive,density.symm ▸ pos,
    compressed,?_,size⟩
  rw [density,diag]

end Holant.Channel
