import Holant.ChannelControl

/-!
# Composition of classical tables

A middle wire contributes the trace of its sector projection. Closing one
leg of the equality table yields precisely this diagonal multiplicity
operator. Inverting it once removes every multiplicity in every subsequent
composition.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Mixing (firstThird lastTwo)

variable [Fintype X] [DecidableEq X] {F : I → Op X}

omit [DecidableEq I] in
theorem Resolution.trace_ne (h : Resolution F) (i : I) : trace (F i) ≠ 0 := by
  have he : trace ((F i)ᴴ * F i) ≠ 0 :=
    fun hz => h.nz _ (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)
  rwa [h.adj,h.idem] at he

def correction (F : I → Op X) := controlled F (fun i => (trace (F i))⁻¹)

omit [DecidableEq I] in
theorem Resolution.correction_unit (h : Resolution F) :
    IsUnit (Channel.left (control F F)) := by
  rw [control_trace]
  exact h.unit h.trace_ne

omit [DecidableEq I] in
theorem Resolution.correction_eq (h : Resolution F) :
    correction F = (Channel.left (control F F))⁻¹ := by
  apply h.correction_unit.mul_left_cancel
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.correction_unit),
    control_trace,correction,h.prod]
  rw [show ((fun i => trace (F i)) * (fun i => (trace (F i))⁻¹)) = (1 : I → ℂ) from
    funext fun i => mul_inv_cancel₀ (h.trace_ne i),h.one]

omit [DecidableEq I] in
theorem Resolution.correction_trace (h : Resolution F) (v w : I → ℂ) :
    trace (controlled F v * correction F * controlled F w) = ∑ i, v i * w i := by
  rw [correction,h.prod,h.prod,controlled,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul,smul_eq_mul,Pi.mul_apply,Pi.mul_apply]
  rw [mul_right_comm,mul_assoc (v i) _ (trace (F i)),inv_mul_cancel₀ (h.trace_ne i),mul_one]

omit [DecidableEq I] in
theorem Resolution.placeFirst (h : Resolution F) (V : I → Op Y) :
    firstThird X (control F V) = control (pairLabels F) (fun p => V p.1) := by
  conv => rhs; unfold control; rw [Fintype.sum_prod_type]
  ext ⟨⟨x,y⟩,u⟩ ⟨⟨z,t⟩,v⟩
  change control F V (x,u) (z,v) * (1 : Op X) y t = _
  simp only [control,pairLabels,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,← Matrix.sum_apply,h.total,mul_right_comm]

omit [DecidableEq I] in
theorem Resolution.placeLast (h : Resolution F) (V : I → Op Y) :
    lastTwo X (control F V) = control (pairLabels F) (fun p => V p.2) := by
  conv => rhs; unfold control; rw [Fintype.sum_prod_type,Finset.sum_comm]
  ext ⟨⟨x,y⟩,u⟩ ⟨⟨z,t⟩,v⟩
  change (1 : Op X) x z * control F V (y,u) (t,v) = _
  simp only [control,pairLabels,Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Matrix.sum_apply,h.total,mul_assoc]

omit [DecidableEq I] in
theorem Resolution.table_mul (h : Resolution F) (A B : Op I) :
    table F (A * B) = Channel.left (firstThird X (table F A) *
      ((1 : Op (X × X)) ⊗ₖ correction F) * lastTwo X (table F Bᵀ)) := by
  rw [table_eq,table,table,h.placeFirst,h.placeLast,← h.pairs.control_const,
    h.pairs.control_mul,h.pairs.control_mul,control_trace]
  apply congrArg (controlled _)
  funext p
  rw [tab,mul_apply,h.correction_trace]
  rfl

end Holant.Channel.Register