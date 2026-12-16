import Holant.ChannelCoupling

/-!
# Commutators and the swap test

The swap is used only as a linear test on coefficients. Its pairing with
a simple tensor is the trace pairing, and every diagonal commutator has
zero swap test.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [Fintype Y]

def ad (A : Op X) : Op X →ₗ[ℂ] Op X where
  toFun B := A * B - B * A
  map_add' B C := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c B := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl

theorem ad_def (A B : Op X) : ad A B = A * B - B * A := rfl

theorem ad_eq_zero {A B : Op X} : ad A B = 0 ↔ A * B = B * A := sub_eq_zero

theorem ad_swap (A B : Op X) : ad A B = -ad B A := (neg_sub _ _).symm

theorem ad_star (A B : Op X) : (ad A B)ᴴ = -ad Aᴴ Bᴴ := by
  rw [ad_def,ad_def,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    neg_sub]

theorem ad_trace (A B : Op X) : trace (ad A B) = 0 := by
  rw [ad_def,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem ad_slide (A B C : Op X) : trace (A * ad B C) = trace (ad A B * C) := by
  rw [ad_def,ad_def,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc B A C,Matrix.trace_mul_comm B]

theorem ad_inner (A B C : Op X) : trace (Bᴴ * ad A C) = trace ((ad Aᴴ B)ᴴ * C) := by
  rw [ad_slide,ad_star,Matrix.conjTranspose_conjTranspose,← ad_swap]

theorem ad_Leibniz (A B C : Op X) : ad A (B * C) = ad A B * C + B * ad A C := by
  simp only [ad_def,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem ad_sum [Fintype K] (f : K → Op X) (B : Op X) :
    ad (∑ k, f k) B = ∑ k, ad (f k) B := by
  simp only [ad_def,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]

theorem ad_add (A B C : Op X) : ad (A+B) C = ad A C + ad B C := by
  simp only [ad_def,Matrix.add_mul,Matrix.mul_add]
  abel

theorem tangent_ad [DecidableEq X] {R : TypedReturns β} {A B : Op X}
    (ha : A ∈ R.lie τX) (hb : B ∈ R.lie τX) : ad A B ∈ R.lie τX :=
  R.bracket ha hb

theorem block_ad_local [DecidableEq Y] (M : Op (X × Y)) (A : Op X) (i j : Y) :
    block (ad M (A ⊗ₖ (1 : Op Y))) i j = ad (block M i j) A := by
  simp [ad_def,block_sub,block_mul,block_tensor,Matrix.one_apply,ite_smul]

omit [Fintype X] [Fintype Y] in
theorem sub_pair (A B : Op X) (C : Op Y) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact sub_mul _ _ _

omit [Fintype X] [Fintype Y] in
theorem pair_sub (A : Op X) (B C : Op Y) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact mul_sub _ _ _

theorem ad_first [DecidableEq Y] (A P : Op X) (Q : Op Y) :
    ad (A ⊗ₖ (1 : Op Y)) (P ⊗ₖ Q) = ad A P ⊗ₖ Q := by
  rw [ad_def,ad_def,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,sub_pair]

theorem ad_second [DecidableEq X] (B Q : Op Y) (P : Op X) :
    ad ((1 : Op X) ⊗ₖ B) (P ⊗ₖ Q) = P ⊗ₖ ad B Q := by
  rw [ad_def,ad_def,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,pair_sub]

def total [DecidableEq X] (A : Op X) : Op (X × X) :=
  A ⊗ₖ (1 : Op X) + (1 : Op X) ⊗ₖ A

omit [Fintype X] in
theorem total_adjoint [DecidableEq X] (A : Op X) : (total A)ᴴ = total Aᴴ := by
  simp only [total,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem ad_total [DecidableEq X] (A P Q : Op X) :
    ad (total A) (P ⊗ₖ Q) = ad A P ⊗ₖ Q + P ⊗ₖ ad A Q := by
  rw [total,ad_add,ad_first,ad_second]

def swapTest : Op (X × X) →ₗ[ℂ] ℂ where
  toFun M := ∑ i, ∑ j, M (i,j) (j,i)
  map_add' M N := by simp [Finset.sum_add_distrib]
  map_smul' c M := by simp [Finset.mul_sum]

theorem swap_pair (P Q : Op X) : swapTest (P ⊗ₖ Q) = trace (P * Q) := rfl

theorem swap_ad [DecidableEq X] (A : Op X) (H : Op (X × X)) :
    swapTest (ad (total A) H) = 0 := by
  rw [block_expansion H]
  simp only [map_sum,ad_total,map_add,swap_pair,ad_slide]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [ad_swap A,Matrix.neg_mul,Matrix.trace_neg,neg_add_cancel]

end Holant.Channel.Mixing