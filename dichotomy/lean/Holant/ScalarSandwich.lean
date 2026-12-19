import Holant.ScalarProduct
import Holant.ClassicalCartesian

/-! Applying the matched sectors at both ends inserts an idempotent
on each edge of the matrix trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Many
open Matrix Function Pauli Pauli.Change Select Finset
open scoped Classical
variable {C D W : Type} {I : W → Type} [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]

namespace Local
variable (pin : (Σ v,I v) ≃ C × Bool) (f : ∀ v, (I v → D) → ℂ)

variable (M : C → Channel.Op D)

def orient (A : Channel.Op D) (b : Bool) := if b then Aᵀ else A

def inside (p : Σ v,I v) := orient (M (pin p).1) (pin p).2

def chosen (v : W) := kron (fun i : I v => inside pin M ⟨v,i⟩) *ᵥ f v

omit [DecidableEq W] [∀ v, DecidableEq (I v)] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] in
theorem inserted (x y : Entry C D) :
    (∏ v, ∏ i : I v, inside pin M ⟨v,i⟩ (layout pin x v i) (layout pin y v i)) =
      kron M x.1 y.1 * kron M y.2 x.2 := by
  let w := fun a : C × Bool =>
    if a.2 then M a.1 (y.2 a.1) (x.2 a.1) else M a.1 (x.1 a.1) (y.1 a.1)
  have e : (∏ a,w a) = kron M x.1 y.1 * kron M y.2 x.2 := by
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,w,ite_true,Bool.false_eq_true,
      ite_false,kron,of_apply,Finset.prod_mul_distrib,mul_comm]
  rw [← e,← pin.prod_comp,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
  simp only [inside,orient,layout,Equiv.coe_fn_mk,w]
  split <;> rfl

omit [DecidableEq D] [Nonempty D] in
theorem sandwich :
    tensor pin (chosen pin f M) = kron M * tensor pin f * kron M := by
  ext x y
  change (∏ v, chosen pin f M v (layout pin (x,y) v)) = _
  simp only [chosen,Matrix.mulVec,dotProduct]
  rw [Fintype.prod_sum,← (layout pin).sum_comp,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  change (∏ v, ∏ i, inside pin M ⟨v,i⟩ (layout pin (x,y) v i) (layout pin (w,z) v i)) *
    tensor pin f w z = _
  rw [inserted]
  exact mul_right_comm _ _ _

omit [DecidableEq D] [Nonempty D] in
theorem closed_insert (h : ∀ a, M a * M a = M a) :
    trace (tensor pin (chosen pin f M)) = trace (kron M * tensor pin f) := by
  rw [sandwich, trace_mul_comm, ← Matrix.mul_assoc,kron_mul]
  simp only [h]

end Local
end Holant.Many
