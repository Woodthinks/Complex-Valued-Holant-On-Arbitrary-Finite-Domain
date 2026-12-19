import Holant.MachineFuseView
import Holant.ClassicalDensity

/-!
# Pairing the selected density with a joint slot action
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Change
open scoped Kronecker

theorem tested_left {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (R : Op (A × B)) (M : Op A) :
    trace (R * (M ⊗ₖ (1 : Op B))) = trace (left R * M) := by
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,left,Matrix.of_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  simp

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {V : Matrix X (Config T) ℂ} (s : Finset I) (f : Config T → ℂ)

theorem seen (hv : Vᴴ * V = 1) (M : Op (Slice T s)) :
    trace (expand V (vecMulVec f (star f)) * Slot.action (jointView V s) M) =
      trace (reduced f (Bundle.view T s) * M) := by
  let e := (Bundle.view T s).split (Bundle.view T sᶜ) rfl
  let g := f ∘ e.symm
  have he : expand (jointView V s) (vecMulVec g (star g)) = expand V (vecMulVec f (star f)) := by
    rw [jointView,column_change]
    apply congrArg (expand V)
    ext
    simp [Matrix.vecMulVec_apply,g,e]
  have hu := jointView_iso V s hv
  have hf : left (vecMulVec g (star g)) = reduced f (Bundle.view T s) := by
    ext x y
    rw [reduced_entry f (Bundle.view T s) (Bundle.view T sᶜ) rfl]
    rfl
  rw [← he,action_apply,expand_mul hu,expand_trace hu,tested_left,hf]

end Holant.Pauli.Slot.Hilbert
