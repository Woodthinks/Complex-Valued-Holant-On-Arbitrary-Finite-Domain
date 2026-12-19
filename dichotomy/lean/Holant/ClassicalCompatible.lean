import Holant.ClassicalRetain

/-!
# Centrality of the original block labels

Each branch is supported in the prescribed physical block. A projection
onto a parent therefore commutes with all slices of the retained state.
Its projection of the marginal is itself the slice selecting that
parent on the opposite bundle.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional

variable {A X Y I J : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]
  {E : I → Op A} {R : I → Op (X × Y)} {F : J → Op X} {parent : I → J}

theorem branch_support {T : Op (X × Y)} {Q : Op X}
    (hp : T.PosSemidef) (hq : Qᴴ = Q) (hs : Q * Channel.left T = Channel.left T)
    (D : Op Y) :
    Q * contraction T D = contraction T D ∧ contraction T D * Q = contraction T D := by
  obtain ⟨V,rfl⟩ := exists_choi hp
  rw [left_choi] at hs
  have hl := projection_kraus V Q hs
  have hr (k) : (V k)ᴴ * Q = (V k)ᴴ := by
    have he := congrArg Matrix.conjTranspose (hl k)
    rwa [Matrix.conjTranspose_mul,hq] at he
  rw [contraction_choi]
  constructor
  · simp only [applyK,Matrix.mul_sum,← Matrix.mul_assoc,hl]
  simp only [applyK,Matrix.sum_mul,Matrix.mul_assoc,hr]

theorem commute_retain (k : Sectors F) (hp : ∀ i, (R i).PosSemidef)
    (hs : ∀ i, F (parent i) * Channel.left (R i) = Channel.left (R i)) (j : J) (D : Op (A × Y)) :
    F j * contraction (retain E R) D = contraction (retain E R) D * F j := by
  rw [retained_slices,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hx,hy⟩ := branch_support (hp i) (k.adj _) (hs i) (reduce (E i) D)
  by_cases he : j = parent i
  · rw [he,hx,hy]
  conv => lhs; rhs; rw [← hx]
  conv => rhs; lhs; rw [← hy]
  rw [← Matrix.mul_assoc,k.orth _ _ he,Matrix.zero_mul,Matrix.mul_assoc,k.orth _ _ (Ne.symm he),
    Matrix.mul_zero]

omit [DecidableEq X] in
theorem image_retain (h : Sectors E) (k : Sectors F)
    (hs : ∀ i, F (parent i) * Channel.left (R i) = Channel.left (R i)) (j : J) :
    ∃ B, F j * Channel.left (retain E R) = contraction (retain E R) B := by
  classical
  let V := fun i : I => if parent i = j then (E i)ᵀ ⊗ₖ (1 : Op Y) else 0
  refine ⟨∑ i, V i,?_⟩
  have hsum : contraction (retain E R) (∑ i, V i) = ∑ i, contraction (retain E R) (V i) := by
    ext x y
    simp only [contraction,Matrix.of_apply,Matrix.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i b => ∑ a, retain E R (x,a) (y,b) * V i a b)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum,left_retain,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul]
  by_cases he : parent i = j
  · rw [show V i = (E i)ᵀ ⊗ₖ (1 : Op Y) from ite_eq_left he,selected h,Change.contraction_id,← he,hs]
  have hz : F j * Channel.left (R i) = 0 := by
    rw [← hs i,← Matrix.mul_assoc,k.orth _ _ (Ne.symm he),Matrix.zero_mul]
  rw [show V i = 0 from ite_eq_right he,hz,smul_zero]
  ext x y
  simp [contraction]

theorem compatible (h : Sectors E) (k : Sectors F) (hp : ∀ i, (R i).PosSemidef)
    (hs : ∀ i, F (parent i) * Channel.left (R i) = Channel.left (R i)) (j : J) :
    Compatible (retain E R) (F j) :=
  ⟨commute_retain k hp hs j,image_retain h k hs j⟩

end Center

end Holant.Pauli

