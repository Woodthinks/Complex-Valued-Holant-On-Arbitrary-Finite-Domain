import Holant.ClassicalRouteReturn

/-!
# A frame-independent separating form

The trace pairing on matrix algebras defines the transpose of a
route without conjugation. Its value on two distinct transfers with
the same endpoints is zero. Its self-value remains nonzero in every
field in which both support ranks are units.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {X K : Type} [Field K] [Fintype X]

def pairing (A B : MapOn X K) : K := trace (B * backwards A)

omit [Fintype X] [Field K] in
theorem backwards_twice (A : MapOn X K) : backwards (backwards A) = A := rfl

theorem backwards_mul (A B : MapOn X K) :
    backwards (A * B) = backwards B * backwards A := by
  ext i j
  change (A * B) (j.2,j.1) (i.2,i.1) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun _ => mul_comm _ _

theorem backwards_trace (A : MapOn X K) : trace (backwards A) = trace A :=
  Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun _ => rfl

theorem pairing_symm (A B : MapOn X K) : pairing A B = pairing B A := by
  rw [pairing,pairing,← backwards_trace (B * backwards A),backwards_mul,backwards_twice]

theorem trace_Y (P : Matrix X X K) : trace (Y P) = P.trace ^ 2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Y,C,conjugation,
    Matrix.of_apply,sq,Finset.sum_mul_sum]

section Coefficients

variable {P Q M N : Matrix X X K} {A : MapOn X K} {p : Prop}

theorem trace_Z (h : Support P) : trace (Z P P) = 1 := by
  have he : trace (Z P P) = trace (P * P) * P.trace⁻¹ := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Z,Matrix.of_apply,
      Matrix.mul_apply,Finset.sum_mul]
  rw [he,h.square,mul_inv_cancel₀ h.unit]

theorem backwards_Z (q : Support P) :
    backwards (Z P Q) = (P.trace * Q.trace⁻¹) • Z Q P := by
  ext i j
  simp only [backwards,Z,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  have hn := q.unit
  field_simp

theorem self_ne (h : Step P Q M A p) : pairing A A ≠ 0 := by
  rw [pairing]
  by_cases hp : p
  · obtain ⟨N,he,rfl⟩ := h.pure hp
    rw [backwards_conjugation,C_mul_C,he.right]
    exact (trace_Y P).trans_ne (pow_ne_zero 2 h.start.unit)
  rw [h.product hp,backwards_Z h.start,Matrix.mul_smul,Z_mul_Z _ _ _ h.finish,
    Matrix.trace_smul,trace_Z h.start,smul_eq_mul,mul_one]
  exact mul_ne_zero h.start.unit (inv_ne_zero h.finish.unit)

end Coefficients

variable [DecidableEq X]
  {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {U V : Placement α D X} {A B : Map X X} {P Q M N : Op X} {p q : Prop}

omit [Fintype X] [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem Both.exchange (h : Both S U V A B) : Both S U V B A := by
  obtain ⟨T,I,r,t,x,y,P,E,F,hk,hg,i,j,rfl,rfl⟩ := h
  exact ⟨T,I,r,t,x,y,P,E,F,hk,hg,j,i,rfl,rfl⟩

theorem Both.separates (H : Physical S) (h : Both S U V A B)
    (hp : Pᴴ = P) (a : Step P Q M A p) (b : Step P Q N B q) (ne : A ≠ B) :
    pairing A B = 0 := by
  by_cases u : p
  · obtain ⟨_,t,e⟩ := a.pure u
    exact Both.trace_orth H h hp t e b ne
  by_cases v : q
  · obtain ⟨_,t,e⟩ := b.pure v
    rw [pairing_symm]
    exact Both.trace_orth H h.exchange hp t e a ne.symm
  exact (ne ((a.product u).trans (b.product v).symm)).elim

end Route

end Holant.Pauli

