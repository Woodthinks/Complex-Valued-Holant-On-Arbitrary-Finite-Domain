import Holant.SharedPush
import Holant.SharedFaithful

/-! The orthogonality identity for a conditional push. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable (A : Bundle B s X) (J : Bundle B t Y) (f : Config B → ℂ)

theorem slot_dot (M N : Op X) :
    star (slot A M f) ⬝ᵥ slot A N f = trace (Mᴴ * N * reduced f A) := by
  let W := view B sᶜ
  let V := unfoldAt f A W rfl
  have h (g k : Config B → ℂ) : star g ⬝ᵥ k =
      trace (unfoldAt k A W rfl * (unfoldAt g A W rfl)ᴴ) := by
    rw [dotProduct,← (A.split W rfl).symm.sum_comp,Fintype.sum_prod_type]
    simp only [trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Pi.star_apply,unfoldAt,Matrix.of_apply,mul_comm]
  rw [h,unfold_slot,unfold_slot,Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc,trace_mul_comm _ Mᴴ]
  simp only [reduced,W,Matrix.mul_assoc]

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem left_first (M : Op X) (R : Op (X × Y)) :
    left ((M ⊗ₖ (1 : Op Y)) * R) = M * left R := by
  ext i j
  simp [left,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pair_trace (M : Op X) (N : Op Y) (R : Op (X × Y)) :
    trace ((M ⊗ₖ N) * R) = trace (M * contraction R Nᵀ) := by
  rw [contraction_left,← left_first,left_trace,← Matrix.mul_assoc,trace_mul_comm _ ((1 : Op X) ⊗ₖ N),
    ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem push_dot (hd : Disjoint s t) (hu : u = s ∪ t) (ha : (reduced f A).PosDef)
    (M : Op X) (N : Op Y) :
    star (slot A M f) ⬝ᵥ slot J N f =
      star (slot A M f) ⬝ᵥ slot A (push (reduced f (A.pair J hd hu)) N) f := by
  rw [slot_dot,← slot_left A J f hd hu M,← slot_right A J f hd hu N,slot_dot,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,pair_trace,Matrix.mul_assoc]
  have h := reduced_left f A J hd hu
  rw [← h, push_left (by rwa [h])]

end Holant.Pauli.Change
