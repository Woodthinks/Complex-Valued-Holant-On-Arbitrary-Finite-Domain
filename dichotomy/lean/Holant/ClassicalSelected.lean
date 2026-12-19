import Holant.ClassicalBlockSlices

/-!
# Label projectors in the reverse channel

The opposite marginal retains the register as a direct sum. Its
coordinate projection commutes with every reverse slice. Reading
after that projection gives exactly the slice of the chosen label.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional

variable {A X Y I : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] {E : I → Op A} {R : I → Op (X × Y)}
  {M : Blocks X (A × Y)} {c : ℂ}

omit [Fintype A] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem reverse_slices (D : Op X) :
    contraction (Conditional.flip (retain E R)) D =
      Register.control (fun i => (E i)ᵀ) (fun i => contraction (Conditional.flip (R i)) D) := by
  ext ⟨a,y⟩ ⟨b,z⟩
  have he (u v : X) :
      Conditional.flip (retain E R) ((a,y),u) ((b,z),v) = ∑ i, E i b a * R i (v,z) (u,y) := by
    change Register.control E R (b,v,z) (a,u,y) = _
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply]
  simp only [contraction,Matrix.of_apply,he,Finset.sum_mul,Register.control,Matrix.sum_apply,
    Matrix.kronecker_apply,Matrix.transpose_apply,Finset.mul_sum]
  change (∑ v, ∑ u, ∑ i, E i b a * R i (v,z) (u,y) * D u v) =
    ∑ i, ∑ v, ∑ u, E i b a * (R i (v,z) (u,y) * D u v)
  rw [Finset.sum_comm (f := fun i v => ∑ u, E i b a * (R i (v,z) (u,y) * D u v))]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [DecidableEq X] in
theorem selector_commutes (h : Sectors E) (he : M.rho = c • retain E R) (i : I) :
    Commutes M ((E i)ᵀ ⊗ₖ (1 : Op Y)) := by
  have hs (D : Op X) : applyK M.reverse.kraus D =
      c • Register.control (fun j => (E j)ᵀ) (fun j => contraction (Conditional.flip (R j)) D) := by
    rw [M.applyK_reverse,← contraction_choi,← flip_choi,
      show choi M.kraus = _ from he,show Conditional.flip (c • retain E R) = c • Conditional.flip (retain E R) from rfl,
      contraction_smul,reverse_slices]
  intro j a d
  let W := (E i)ᵀ ⊗ₖ (1 : Op Y)
  let D := M.reverse.reverse.shared j a d
  have ht : W * applyK M.reverse.kraus D = applyK M.reverse.kraus D * W := by
    rw [hs,Matrix.mul_smul,Matrix.smul_mul,Register.control,Matrix.mul_sum,Matrix.sum_mul]
    apply congrArg (c • ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    by_cases hk : i = k
    · rw [hk]
    rw [← Matrix.transpose_mul,← Matrix.transpose_mul,h.orth _ _ hk,h.orth _ _ (Ne.symm hk)]
  unfold D at ht
  rw [Slice.extract,Matrix.mul_smul,Matrix.smul_mul] at ht
  exact smul_right_injective _ (Slice.scalar_ne _ _ _ _) ht

theorem reduce_product (P Q : Op A) (D : Op (A × Y)) :
    reduce P ((Qᵀ ⊗ₖ (1 : Op Y)) * D) = reduce (Q * P) D := by
  ext a b
  simp only [reduce,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.transpose_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

omit [Fintype X] [DecidableEq X] in
theorem select_slice (h : Sectors E) (i : I) (D : Op (A × Y)) :
    contraction (retain E R) (((E i)ᵀ ⊗ₖ (1 : Op Y)) * D) = contraction (R i) (reduce (E i) D) := by
  rw [retained_slices,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [reduce_product,h.idem]
  intro j _ hj
  rw [reduce_product,h.orth i j hj.symm]
  ext a b
  simp [contraction,reduce]

end Center

end Holant.Pauli

