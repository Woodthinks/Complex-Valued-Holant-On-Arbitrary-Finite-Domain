import Holant.MachineScanRetained

/-! Four synchronized copies of a sector projection. The formula
involves the sum of the two-copy sectors alone, so extraction can
proceed over the starting field without naming the sectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


abbrev Pair (X : Type) := X × X
abbrev Four (X : Type) := Pair (Pair X)

def weave (X : Type) : Equiv.Perm (Four X) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def quad (Q : Matrix (Pair X) (Pair X) K) : Matrix (Four X) (Four X) K :=
  (Q ⊗ₖ Q) * (Q ⊗ₖ (1 : Matrix (Pair X) (Pair X) K)).submatrix (weave X) (weave X)

omit [Fintype X] [DecidableEq X] in
theorem weaving (A B C D : Matrix X X K) :
    ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)).submatrix (weave X) (weave X) =
      (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D) := by
  ext ⟨⟨x,y⟩,a,b⟩ ⟨⟨p,q⟩,r,s⟩
  simp only [Matrix.submatrix_apply,weave,Equiv.coe_fn_mk,Matrix.kronecker_apply]
  ac_rfl

variable {E : I → Matrix X X K}

omit [Fintype X] in
theorem second_copy (E : I → Matrix X X K) :
    ((∑ i, E i ⊗ₖ E i) ⊗ₖ (1 : Matrix (Pair X) (Pair X) K)).submatrix (weave X) (weave X) =
      ∑ i, (E i ⊗ₖ (1 : Matrix X X K)) ⊗ₖ (E i ⊗ₖ (1 : Matrix X X K)) := by
  rw [← Matrix.one_kronecker_one]
  ext i j
  rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun M : Matrix (Four X) (Four X) K => M i j)
    (weaving (E a) (E a) 1 1)

theorem part (hi : ∀ i, E i * E i = E i) (ho : ∀ i j, i ≠ j → E i * E j = 0) (i : I) :
    (∑ j, E j ⊗ₖ E j) * (E i ⊗ₖ (1 : Matrix X X K)) = E i ⊗ₖ E i := by
  classical
  rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← Matrix.mul_kronecker_mul,hi,Matrix.mul_one]
  intro j _ h
  rw [← Matrix.mul_kronecker_mul,ho j i h,Matrix.zero_kronecker]

theorem expanded (hi : ∀ i, E i * E i = E i) (ho : ∀ i j, i ≠ j → E i * E j = 0) :
    quad (∑ i, E i ⊗ₖ E i) = ∑ i, (E i ⊗ₖ E i) ⊗ₖ (E i ⊗ₖ E i) := by
  rw [quad,second_copy,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_kronecker_mul,part hi ho]

end Holant.Oracle.Chart.Purify
