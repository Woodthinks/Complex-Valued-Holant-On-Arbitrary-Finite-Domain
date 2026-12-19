import Holant.ChannelFlagScanSpectrum

/-!
# Matrix units of the partial swap
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

open Holant.Pauli
open scoped ComplexOrder MatrixOrder
variable {J : Type} [Fintype J]

open Holant.Pauli.MatchedSpace Holant.Pauli.Center
variable (M : Blocks X Y)

theorem exchange_unit (i : Fin M.n) (a d u t : M.A i) :
    M.shared i a d * M.shared i u t =
      if d = u then M.shared i a t else 0 := by
  rw [Blocks.shared,Blocks.shared,Matrix.sum_mul]
  by_cases h : d = u
  · subst u
    rw [ite_eq_left rfl,Blocks.shared]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum,sum_eq_single_of_mem b (mem_univ b),Frame.unit_mul,ite_eq_left rfl]
    intro c _ hc
    simp [Frame.unit_mul,Ne.symm hc]
  rw [ite_eq_right h]
  exact sum_eq_zero fun b _ => by rw [Matrix.mul_sum]; simp [Frame.unit_mul,h]

theorem shared_cross {i j : Fin M.n} (h : i ≠ j) (a d : M.A i) (u t : M.A j) :
    M.shared i a d * M.shared j u t = 0 := by
  rw [Blocks.shared,Blocks.shared,Matrix.sum_mul]
  refine sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_sum]
  exact sum_eq_zero fun c _ => by
    rw [Frame.unit_mul,ite_eq_right (fun e => h (Sigma.mk.inj e).1)]

def paired (i : Fin M.n) := block M i ⊗ₖ block M i

theorem paired_idem (i : Fin M.n) : paired M i * paired M i = paired M i := by
  rw [paired,← mul_kronecker_mul,block_diag]

theorem paired_orth (i j : Fin M.n) (h : i ≠ j) : paired M i * paired M j = 0 := by
  rw [paired,paired,← mul_kronecker_mul,block_mul,ite_eq_right h,zero_kronecker]

theorem partial_cross (i j : Fin M.n) (h : i ≠ j) :
    partialSwap M i * partialSwap M j = 0 := by
  simp only [partialSwap,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,
    shared_cross M h,zero_kronecker,sum_const_zero]

theorem partial_row (i : Fin M.n) (a d : M.A i) :
    (M.shared i a d ⊗ₖ M.shared i d a) * partialSwap M i =
      M.shared i a a ⊗ₖ M.shared i d d := by
  rw [partialSwap,Matrix.mul_sum,sum_eq_single_of_mem d (mem_univ d)]
  · rw [Matrix.mul_sum,sum_eq_single_of_mem a (mem_univ a),← mul_kronecker_mul,
      exchange_unit,exchange_unit,ite_eq_left rfl,ite_eq_left rfl]
    intro t _ ht
    rw [← mul_kronecker_mul,exchange_unit M i d a t d,ite_eq_right (Ne.symm ht),
      kronecker_zero]
  intro u _ hu
  rw [Matrix.mul_sum]
  exact sum_eq_zero fun t _ => by
    rw [← mul_kronecker_mul,exchange_unit M i a d u t,ite_eq_right (Ne.symm hu),zero_kronecker]

theorem partial_square (i : Fin M.n) : partialSwap M i * partialSwap M i = paired M i := by
  conv_lhs => lhs; rw [partialSwap]
  simp only [Matrix.sum_mul,partial_row]
  ext ⟨k,l⟩ ⟨s,t⟩
  simp only [paired,block_shared,Matrix.sum_apply,Matrix.kronecker_apply,sum_mul,mul_sum]
  exact sum_comm

theorem paired_partial (i j : Fin M.n) :
    paired M i * partialSwap M j = if i = j then partialSwap M i else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,paired,partialSwap]
    have hs (a d : M.A i) : block M i * M.shared i a d = M.shared i a d := by
      rw [block_shared,Matrix.sum_mul,sum_eq_single_of_mem a (mem_univ _),
        exchange_unit,ite_eq_left rfl]
      exact fun b _ hb => by rw [exchange_unit,ite_eq_right hb]
    simp only [Matrix.mul_sum,← mul_kronecker_mul,hs]
  rw [ite_eq_right h,← partial_square,Matrix.mul_assoc,partial_cross M i j h,Matrix.mul_zero]


end ReplayOp
end Holant.Channel.Filtration