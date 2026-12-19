import Holant.CartanMatrix
import Holant.CartanProduct
import Holant.SharedProjection

/-! The real metric on infinitesimal directions inherited from the tensor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

open Holant.Cartan

theorem metric_symm (x y : X → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  have he : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
    simp [dotProduct,star_sum,mul_comm]
  rw [← he,Complex.star_def,Complex.conj_re]

variable [DecidableEq X] (f : Config B → ℂ) (A : Bundle B s X)
    (R : Set (Op X))

@[instance_reducible] def metric (h : (reduced f A).PosDef) :
    Form (symmetries R (reduced f A)) where
  inner x y := (star (slot A x f) ⬝ᵥ slot A y f).re
  conj_inner_symm x y := metric_symm _ _
  re_inner_nonneg x := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
  add_left x y z := by
    change (star (slot A (x.val + y.val) f) ⬝ᵥ slot A z f).re = _
    rw [slot_add,star_add,add_dotProduct,Complex.add_re]
  smul_left x y c := by
    change (star (slot A (c • x.val) f) ⬝ᵥ slot A y f).re = c * _
    rw [← Complex.coe_smul,slot_scale,star_smul,smul_dotProduct,smul_eq_mul,
      Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul]
  definite x hx := by
    let v := slot A x f
    have he : star v ⬝ᵥ v = 0 := Complex.ext hx
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2.symm
    have hv := dotProduct_star_self_eq_zero.mp he
    apply Subtype.ext
    apply (slot_faithful A f).mp h
    change v = slot A 0 f
    rw [hv]
    ext
    simp [slot,kernel]

omit [DecidableEq X] in
theorem cyclic_trace {D L M N : Op X} (hm : Commute M D) (hn : Commute N D) :
    trace (br L M * N * D) = trace (br N L * M * D) := by
  simp only [br,Matrix.smul_mul,Matrix.sub_mul,Matrix.trace_smul,Matrix.trace_sub]
  congr 2
  · rw [Matrix.mul_assoc (L*M) N D,hn.eq,← Matrix.mul_assoc,trace_mul_comm _ N]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc (L*N) M D,hm.eq,← Matrix.mul_assoc (L*N),trace_mul_comm _ M]
  simp only [Matrix.mul_assoc]

theorem metric_cyclic (h : (reduced f A).PosDef)
    (hm : ∀ M ∈ R, ∀ N ∈ R, M * N ∈ R) (x y z : symmetries R (reduced f A)) :
    (metric f A R h).inner ((compact R _ hm).op x y) z =
    (metric f A R h).inner ((compact R _ hm).op z x) y := by
  change (star (slot A (br x y) f) ⬝ᵥ slot A z f).re =
    (star (slot A (br z x) f) ⬝ᵥ slot A y f).re
  rw [slot_dot,slot_dot,(br_hermitian x.property.2.1 y.property.2.1).eq,
    (br_hermitian z.property.2.1 x.property.2.1).eq,
    cyclic_trace y.property.2.2 z.property.2.2]

end Holant.Pauli.Change
