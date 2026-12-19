import Holant.ClassicalRoutePartner
import Holant.MachineTransitionLaws

/-!
# Comparison in the order of the traversal

Products in the route algorithm are lists read from the left.
The first position is the output matrix space of their product.
The independent tensor copies used at successive visits realize
such products on a joint physical register.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X]
  [DecidableEq A] [DecidableEq X] {E : I → Op A}
  {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D A} {V W : Placement α D X}
  {F : I → Map X X}

omit [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem reverse_control (hg : Available S U E V W F) :
    Available S U E W V (fun i => (F i)ᵀ) := by
  have h := ((same U).parallel (swap W V)).move hg
  rw [control_move] at h
  exact h

omit [DecidableEq X] in
theorem common_output_support {P Q R M N : Op X}
    (p : Support P) (r : Support R) (h : Pure P Q M N) :
    ∃ v, v ≠ 0 ∧ v ∈ input (C M N)ᵀ ∧ v ∈ input (Z P R)ᵀ := by
  obtain ⟨v,hv,hn⟩ := input_live (Q := Pᵀ) ⟨by rw [← Matrix.transpose_mul,p.square],
    by rw [Matrix.trace_transpose]; exact p.unit⟩
  have ha : Z Pᵀ Pᵀ = (Z P P)ᵀ := by
    ext i j
    simp [Z, Matrix.trace_transpose,mul_comm]
  rw [ha] at hv
  refine ⟨v,hn,?_,?_⟩
  · apply input_le (Z Q P)ᵀ (C M N)ᵀ
    rwa [← Matrix.transpose_mul,C_mul_Z _ _ _ _ _ h p]
  apply input_le (Z R P)ᵀ (Z P R)ᵀ
  rwa [← Matrix.transpose_mul,Z_mul_Z _ _ _ r]

theorem pure_excludes_product_left [DecidableEq I] (H : Physical S) (h : Code S U E)
    (hg : Available S U E V W F) {i j : I} {P Q R M N : Op X}
    (p : Support P) (r : Support R) (hd : 1 < P.rank)
    (m : Pure P Q M N) (hi : F i = C M N) (hj : F j = Z P R) : False := by
  obtain ⟨v,hn,ha,hb⟩ := common_output_support p r m
  rw [← hi] at ha
  rw [← hj] at hb
  have he := common_input H h (reverse_control hg) i j hn ha hb
  have hr : (F i)ᵀᴴ.rank = (F j)ᵀᴴ.rank :=
    congrArg (fun T : Submodule ℂ (X × X → ℂ) => Module.finrank ℂ T) he
  rw [Matrix.rank_conjTranspose,Matrix.rank_conjTranspose,Matrix.rank_transpose,
    Matrix.rank_transpose,hi,hj] at hr
  have hy := conjugation_rank p (P := P) (M := P) (N := P)
    ⟨p.square,p.square,p.square,p.square⟩
  have hz := Matrix.rank_mul_le_left (C M N) (C N M)
  rw [C_mul_C,m.right] at hz
  exact hd.not_ge (hy.trans (hz.trans (hr.le.trans (trace_rank P R))))

end Route

end Holant.Pauli

