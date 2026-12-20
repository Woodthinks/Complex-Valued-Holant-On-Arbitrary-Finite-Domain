import Holant.ClassicalUniformPrefixWindow
import Holant.ClassicalPulled

/-! The contraction image survives passage to the intrinsic support of
the prefix. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem relabel_expand (V : Matrix X Y ℂ) (R : Op Y)
    {X' Y' : Type} [Fintype X'] [Fintype Y'] (e : X' ≃ X) (g : Y' ≃ Y) :
    (expand V R).submatrix e e = expand (V.submatrix e g) (R.submatrix g g) := by
  unfold expand
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

omit [DecidableEq Y] [DecidableEq A] in
theorem reassociate_expand_middle (V : Matrix Y A ℂ) (R : Op ((X × A) × Z)) :
    reassociate (expand (((1 : Op X) ⊗ₖ V) ⊗ₖ (1 : Op Z)) R) =
      expand ((1 : Op X) ⊗ₖ (V ⊗ₖ (1 : Op Z))) (reassociate R) := by
  let e : X × (Y × Z) ≃ (X × Y) × Z := (Equiv.prodAssoc X Y Z).symm
  let g : X × (A × Z) ≃ (X × A) × Z := (Equiv.prodAssoc X A Z).symm
  have inclusion :
      ((((1 : Op X) ⊗ₖ V) ⊗ₖ (1 : Op Z)).submatrix e g) =
        (1 : Op X) ⊗ₖ (V ⊗ₖ (1 : Op Z)) := by
    ext ⟨x,y,z⟩ ⟨x',a,z'⟩
    simp only [Matrix.submatrix_apply,e,g,Equiv.prodAssoc_symm_apply,
      Matrix.kronecker_apply]
    ring
  have result := relabel_expand (((1 : Op X) ⊗ₖ V) ⊗ₖ (1 : Op Z)) R e g
  rw [inclusion] at result
  exact result

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem reassociate_positive {R : Op ((X × Y) × Z)} (positive : R.PosSemidef) :
    (reassociate R).PosSemidef := by
  have h := positive.submatrix ((Equiv.prodAssoc X Y Z).symm)
  exact h

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  [∀ i,DecidableEq (D i)] {f : Config D → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)

theorem PrefixWindow.middle_change_surjective (nontrivial : 1 < ready.ranks.dim j)
    (dependent : ready.ranks.dependent j (insert W.i W.s)) :
    Function.Surjective (contraction (reassociate (W.middleDensity K))) := by
  intro T
  obtain ⟨B,hB⟩ := W.change_surjective nontrivial dependent T
  refine ⟨expand ((K.inclusion ⊗ₖ (1 : Op (D W.i)))ᵀ) B,?_⟩
  rw [← W.middle_compressed K,PrefixSupport.jointInclusion,reassociate_expand_middle] at hB
  rw [Center.lift_slice (1 : Op (D j)) (K.inclusion ⊗ₖ (1 : Op (D W.i)))
    (reassociate_positive (W.middleDensity_positive K)) B] at hB
  simpa only [expand,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] using hB

end Holant.Pauli.Change
