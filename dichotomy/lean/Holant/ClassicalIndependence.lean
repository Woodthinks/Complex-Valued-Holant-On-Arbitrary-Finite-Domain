import Holant.ClassicalRange
import Holant.ClassicalLaw

/-!
# The identity summand at the first change

The marginal on the distinguished position and the preceding prefix
is a product. Independence from the new position forces a unique
left factor over the identity on the prefix. Full dependence after
the change supplies full left rank. These are the inputs of the
matrix splitting lemma.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def skip (R : Op ((X × Y) × Z)) : Op (X × Z) :=
  Matrix.of fun p q => ∑ y, R ((p.1,y),p.2) ((q.1,y),q.2)

omit [Fintype X] in
theorem left_contraction (R : Op ((X × Y) × Z)) (B : Op Z) :
    left (contraction R B) = contraction (skip R) B := by
  ext i j
  simp only [left,contraction,skip,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

omit [Fintype X] in
theorem product_contraction (A : Op X) (B C : Op Z) :
    contraction (A ⊗ₖ B) C = (∑ j, ∑ i, B i j * C i j) • A := by
  ext x y
  simp only [contraction,Matrix.of_apply,Matrix.kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [Fintype X] in
theorem left_product (A : Op X) (B : Op Y) : left (A ⊗ₖ B) = trace B • A := by
  ext i j
  simp only [left,Matrix.of_apply,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.trace,Matrix.diag_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype X] in
theorem contraction_id [DecidableEq Z] (R : Op (X × Z)) : contraction R 1 = left R := by
  ext i j
  simp [contraction,left,Matrix.one_apply]

variable {R : Op ((X × Y) × Z)} {H : Op X} {G : Op Y} {D : Op Z}
  {P : Op ((X × X) × (Y × Y))}
  [DecidableEq X] [DecidableEq Y] (h : Communicates R H G P)

include h in
theorem contains_identity [DecidableEq Z] (hl : left R = (H*H) ⊗ₖ (G*G)) :
    Contains P (flatten (1 : Op X)) (flatten (1 : Op Y)) := by
  change vector ((1 : Op X) ⊗ₖ (1 : Op Y)) ∈ LinearMap.range P.mulVecLin
  apply (h _).mpr
  refine ⟨1,?_⟩
  rw [Matrix.one_kronecker_one,Matrix.mul_one,← Matrix.mul_kronecker_mul,contraction_id,hl]

include h in
theorem unique_left (hh : IsUnit H) (hg : trace (G*G) = 1)
    (hi : skip R = (H*H) ⊗ₖ D) :
    UniqueLeft P (flatten (1 : Op X)) (flatten (1 : Op Y)) := by
  intro u hu
  obtain ⟨A,rfl⟩ := flatten.surjective u
  change vector (A ⊗ₖ (1 : Op Y)) ∈ LinearMap.range P.mulVecLin at hu
  obtain ⟨B,hB⟩ := (h _).mp hu
  have he := congrArg left hB
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,left_product,
    hg,one_smul,left_contraction,hi,product_contraction] at he
  let c := ∑ j, ∑ i, D i j * B i j
  refine ⟨c,?_⟩
  rw [← map_smul]
  apply congrArg flatten
  apply hh.mul_right_inj.mp
  apply hh.mul_left_inj.mp
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  exact he

include h in
theorem splitting [DecidableEq Z] [Nonempty X] [Nonempty Y]
    (hm : Matched P) (hh : IsUnit H) (hg : IsUnit G) (ht : trace (G*G) = 1)
    (hl : left R = (H*H) ⊗ₖ (G*G)) (hi : skip R = (H*H) ⊗ₖ D)
    (hr : Function.Surjective (contraction (reassociate R))) :
    ∃ (N : Blocks (X × X) (Y × Y)) (_ : Zero (Fin N.n)), N.rho = P ∧
      ∃ Q : Splitting X (Fin N.n), ∀ i, Q.proj i = matrixProject (MatchedSpace.block N i) := by
  have hp : P.PosSemidef := by obtain ⟨M,rfl⟩ := hm; exact M.rho_pos
  exact MatchedSpace.origin hm (full_left hp h hh hg hr)
    (flatten.map_ne_zero_iff.mpr one_ne_zero) (contains_identity h hl) (unique_left h hh ht hi)

end Change

end Holant.Pauli

