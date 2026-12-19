import Holant.ClassicalLiftBlock

/-!
# The Choi gate of a transfer

Both pure and product transfers have the same first marginal,
the source projection. This determines the normalization before
reordering the two outputs into a displayed map.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Route

open Transition Slot.Hilbert

variable {X : Type} [Fintype X] [DecidableEq X]
  {P Q M N : Op X} {A : Map X X} {p : Prop}

def choiGate (T : Map X X) : Op (X × X) :=
  (fold T).submatrix (Equiv.prodComm X X) (Equiv.prodComm X X)

omit [DecidableEq X] [Fintype X] in
theorem choi_swap (T : Map X X) :
    (choiGate T).submatrix (Equiv.prodComm X X) (Equiv.prodComm X X) = fold T := rfl

omit [DecidableEq X] in
theorem choi_left (h : Step P Q M A p) : left (choiGate A) = P :=
  folded_start h

omit [DecidableEq X] [Fintype X] in
theorem choi_C (M : Op X) : choiGate (C M Mᴴ) = shell M := rfl

omit [DecidableEq X] in
theorem choi_Z (P Q : Op X) : choiGate (Z P Q) = Q.trace⁻¹ • (P ⊗ₖ Qᵀ) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  exact mul_comm _ _

theorem choi_shape (h : Step P Q M A p) (hp : P.PosSemidef) : Shape (choiGate A) := by
  refine ⟨by rw [choi_left h]; exact hp,by rw [choi_left h,h.start.square],?_⟩
  rw [choi_left h]
  by_cases e : p
  · obtain ⟨N,hn,rfl⟩ := h.pure e
    ext ⟨x,y⟩ ⟨z,w⟩
    change _ = M x y * N w z
    simp only [choiGate,fold,C,conjugation,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.of_apply,
      Matrix.kronecker_apply,Fintype.sum_prod_type,Equiv.prodComm_apply,Prod.swap_prod_mk,
      Matrix.one_apply,ite_mul,mul_ite,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    conv_rhs => rw [← hn.onP]
    simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  rw [h.product e,choi_Z,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
    h.start.square,Matrix.one_mul]

theorem display_map {C D A I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
    [Fintype I] [Fintype A] [DecidableEq A] {E : I → Op A}
    {R : Placement C D A} {Q U : Placement C D X} (H : Physical S) (code : Display.Code S R E)
    {T : I → Map X X} {L : I → Op (X × X)}
    (hl : (R.pair (Q.pair U)).Allows S (Register.control E L))
    (hs : ∀ i, Shape (choiGate (T i)))
    (he : ∀ i, ∃ z : ℂ, 0 < z ∧ L i = z • choiGate (T i)) :
    Available S R E U Q T := by
  have hg := Slot.Hilbert.normalize H code (T := fun i => choiGate (T i)) hl hs he
  have hf := Slot.Spread.repack (Conditional.swap U Q) hg
  simp only [choi_swap] at hf
  exact hf

end Route

end Holant.Pauli

