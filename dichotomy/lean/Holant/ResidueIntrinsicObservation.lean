import Holant.ResidueIntrinsicCircuit
import Holant.MachinePureProjective

/-! A surjective contraction detects every nonzero operator against
some member of a fixed basis, without having to select a right inverse. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y L : Type} [Fintype X] [Fintype Y] [Fintype L]

def test (R : Op X) : Op X →ₗ[ℂ] ℂ where
  toFun U := ∑ b,∑ a,R a b * U b a
  map_add' U V := by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a U := by
    simp only [RingHom.id_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

theorem test_formula (R U : Op X) : test R U = ∑ b,∑ a,R a b * U b a := rfl

theorem test_contraction (R : Op (X × Y)) (P : Op X) (Q : Op Y) :
    test R (P ⊗ₖ Q) = test (Channel.contraction R Qᵀ) P := by
  simp only [test_formula,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Channel.contraction,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finset.sum_congr rfl fun c _ => by ring

theorem test_separates {P : Op X} (nz : P ≠ 0) :
    ∃ R : Op X,test R P ≠ 0 := by
  by_contra! vanishes
  apply nz
  ext b a
  have e := vanishes (Matrix.single a b 1)
  rw [test_formula,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)] at e
  · simpa [Matrix.single_apply] using e
  · intro c _ ne
    simp [Ne.symm ne]

theorem basis_test (R : Op (X × Y)) (P : Op X) (Q : L → Op Y)
    (basis : ∀ M : Op Y,∃ c : L → ℂ,M = ∑ l,c l • Q l)
    (onto : Function.Surjective (Channel.contraction R)) (live : P ≠ 0) :
    ∃ l,test R (P ⊗ₖ Q l) ≠ 0 := by
  obtain ⟨A,nz⟩ := test_separates live
  obtain ⟨B,hB⟩ := onto A
  have pos : test R (P ⊗ₖ Bᵀ) ≠ 0 := by
    rw [test_contraction,Matrix.transpose_transpose,hB]
    exact nz
  obtain ⟨c,hc⟩ := basis Bᵀ
  have e : P ⊗ₖ Bᵀ = ∑ l,c l • (P ⊗ₖ Q l) := by
    rw [hc]
    ext ⟨a,b⟩ ⟨u,v⟩
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  by_contra! none
  apply pos
  rw [e,map_sum]
  simp [none]

theorem batch_test [DecidableEq Y] [AddCommGroup L]
    (R : Op (X × Y)) (P : Op X) (T : Projective Y L)
    (onto : Function.Surjective (Channel.contraction R)) (live : P ≠ 0) :
    ∃ l,test R (P ⊗ₖ T.U l) ≠ 0 := by
  apply basis_test R P T.U _ onto live
  intro M
  obtain ⟨e,eq⟩ := T.basis
  refine ⟨e.repr M,?_⟩
  simpa only [eq] using (e.sum_repr M).symm

end Holant.Pauli.Change.Observation
