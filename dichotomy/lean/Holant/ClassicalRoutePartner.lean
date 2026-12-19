import Holant.ClassicalRouteInput
import Holant.MachineTransition

/-!
# Determinacy of a pure visit

The two products ending at a proposed exit share a nonzero scalar
return on the initial matrix space. One of them cannot be a pure
passage and the other a product passage when the starting block has
dimension at least two. This argument applies at any path length.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X : Type} [Fintype X]
  {P Q R M N : Op X}

theorem entry_ne (q : Support Q) : ∃ a b, Q a b ≠ 0 := by
  by_contra! h
  exact q.unit (by rw [show Q = 0 from Matrix.ext h, Matrix.trace_zero])

theorem conjugation_rank (q : Support Q) (h : Pure P Q M N) :
    Q.rank ≤ (C M N).rank := by
  obtain ⟨a,b,he⟩ := entry_ne q
  have hs : (C Q Q).submatrix (fun i => (i,b)) (fun j => (j,a)) = (Q a b) • Q :=
    Matrix.ext fun i j => mul_comm _ _
  have ht := Matrix.rank_submatrix_le (C Q Q) (fun i => (i,b)) (fun j => (j,a))
  rw [hs, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero he)] at ht
  exact ht.trans (by
    have hz := Matrix.rank_mul_le_right (C N M) (C M N)
    rwa [C_mul_C,h.left] at hz)

theorem trace_rank (P Q : Op X) : (Z P Q).rank ≤ 1 := by
  have he : Z P Q = vecMulVec (fun a : X × X => P a.1 a.2)
      (fun b : X × X => Q b.2 b.1 * Q.trace⁻¹) :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem input_le (A B : Map X X) : input (A * B) ≤ input B := by
  rintro _ ⟨x,rfl⟩
  exact ⟨Aᴴ *ᵥ x,by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,Matrix.conjTranspose_mul]⟩

theorem input_live (q : Support Q) : ∃ v ∈ input (Z Q Q), v ≠ 0 := by
  obtain ⟨a,b,h⟩ := entry_ne q
  let x : X × X → ℂ := Pi.single (a,b) (1 : ℂ)
  refine ⟨(Z Q Q)ᴴ *ᵥ x, ⟨x,rfl⟩,?_⟩
  intro he
  have ht := congrFun he (b,a)
  simp [x,Matrix.mulVec, dotProduct, Pi.single_apply, Z,h,q.unit] at ht

variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [DecidableEq X]
  {E : I → Op A} {α D : Type} [Fintype α] [DecidableEq α] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D A} {V W : Placement α D X}
  {F : I → Map X X}

theorem pure_excludes_product (H : Physical S) (h : Code S U E)
    (hg : Available S U E V W F) {i j : I}
    (q : Support Q) (r : Support R) (hd : 1 < Q.rank)
    (p : Pure P Q M N) (hi : F i = C M N) (hj : F j = Z R Q) : False := by
  obtain ⟨v,hv,hn⟩ := input_live q
  have ha : v ∈ input (F i) := by
    rw [hi]
    apply input_le (Z Q P) (C M N)
    rwa [Z_mul_C _ _ _ _ _ p q]
  have hb : v ∈ input (F j) := by
    rw [hj]
    apply input_le (Z Q R) (Z R Q)
    rwa [Z_mul_Z _ _ _ r]
  have he := common_input H h hg i j hn ha hb
  have hr : (F i)ᴴ.rank = (F j)ᴴ.rank := congrArg (fun T : Submodule ℂ (X × X → ℂ) => Module.finrank ℂ T) he
  rw [Matrix.rank_conjTranspose,Matrix.rank_conjTranspose,hi,hj] at hr
  exact hd.not_ge ((conjugation_rank q p).trans (hr.le.trans (trace_rank R Q)))

end Route

end Holant.Pauli

