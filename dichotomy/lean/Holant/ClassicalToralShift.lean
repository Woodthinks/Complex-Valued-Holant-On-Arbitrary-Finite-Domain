import Holant.ClassicalToralRank
import Holant.ClassicalAlong
import Holant.ClassicalPure
import Holant.ClassicalCore

/-!
# Invariance of all cut ranks under invertible product filters

The argument compares the ranks of coefficient matrices directly.
This permits nonunitary filters on either side of a cut.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Pauli
namespace Change

open Matrix Channel Bundle
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (U : ∀ i, Op (D i)) (f : Config D → ℂ) (s : Finset I)

theorem split_kron :
    unfoldAt (kron U *ᵥ f) (view D s) (view D sᶜ) rfl =
      Along.slice U s * unfoldAt f (view D s) (view D sᶜ) rfl * (Along.slice U sᶜ)ᵀ := by
  let e := (view D s).split (view D sᶜ) rfl
  have he (x y : Config D) : kron U x y =
      Along.slice U s (e x).1 (e y).1 * Along.slice U sᶜ (e x).2 (e y).2 := by
    let p := fun i => U i (x i) (y i)
    change (∏ i, p i) = (∏ i : s, p i) * ∏ i : (sᶜ : Finset I), p i
    rw [Finset.prod_coe_sort, Finset.prod_coe_sort, Finset.prod_mul_prod_compl]
  ext x y
  change ∑ a, kron U (e.symm (x,y)) a * f a = _
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type,he,Equiv.apply_symm_apply,Matrix.mul_apply,Finset.sum_mul,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  change _ = Along.slice U s x a * f (e.symm (a,b)) * Along.slice U sᶜ y b
  ring

theorem rank_filter_le :
    (reduced (kron U *ᵥ f) (view D s)).rank ≤ (reduced f (view D s)).rank := by
  rw [reduced_eq _ _ (view D sᶜ) rfl, reduced_eq f _ (view D sᶜ) rfl,
    Matrix.rank_self_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose, split_kron]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable [∀ i, DecidableEq (D i)]

def ProductChange (f g : Config D → ℂ) : Prop :=
  ∃ (U V : ∀ i, Op (D i)) (c : ℂ), c ≠ 0 ∧
    (∀ i, V i * U i = 1) ∧ g = c • (kron U *ᵥ f)

variable {f g : Config D → ℂ}

omit [∀ i, Nonempty (D i)] in
theorem ProductChange.symmetric (h : ProductChange f g) : ProductChange g f := by
  obtain ⟨U,V,c,hc,hu,rfl⟩ := h
  refine ⟨V,U,c⁻¹,inv_ne_zero hc,fun i => mul_eq_one_comm.mp (hu i),?_⟩
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,kron_mul,funext hu,kron_one,
    Matrix.one_mulVec,inv_smul_smul₀ hc]

omit [∀ i, Nonempty (D i)] in
theorem ProductChange.zero (h : ProductChange f g) : f = 0 → g = 0 := by
  obtain ⟨U,_,c,_,_,rfl⟩ := h
  intro e
  rw [e,Matrix.mulVec_zero,smul_zero]

theorem ProductChange.rank_le (h : ProductChange f g) :
    (reduced g (view D s)).rank ≤ (reduced f (view D s)).rank := by
  obtain ⟨U,_,c,hc,_,rfl⟩ := h
  rw [reduced_scale,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc (star_ne_zero.mpr hc)))]
  exact rank_filter_le U f s

theorem ProductChange.rank (h : ProductChange f g) {s : Finset I} {X : Type}
    [Fintype X] (A : Bundle D s X) : (reduced g A).rank = (reduced f A).rank := by
  rw [reduced_rank _ _ (view D s), reduced_rank f _ (view D s)]
  exact le_antisymm (h.rank_le s) (h.symmetric.rank_le s)

end Change

end Holant.Pauli

