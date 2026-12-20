import Holant.ClassicalDistinct
import Holant.ClassicalDisplay

/-! Inverting a nonnegative controlled table also handles branches with
zero weight; these branches remain zero under the supported inverse. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Conditional
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {E : I → Op X} (h : Sectors E) {f : I → ℂ} (nonnegative : ∀ i,0 ≤ f i)

theorem diag_inv_nonnegative :
    powerAt (diag_pos h nonnegative) (-1) = diag E (fun i => (f i)⁻¹) := by
  let J := {i // f i ≠ 0}
  let F : J → Op X := fun i => E i.val
  have sectors : Sectors F := {
    adj i := h.adj i.val
    idem i := h.idem i.val
    orth i j ne := h.orth i.val j.val (fun e => ne (Subtype.ext e))
    live i := h.live i.val }
  have positive (i : J) : 0 < f i.val := lt_of_le_of_ne (nonnegative i.val) (Ne.symm i.property)
  have restrict (g : I → ℂ) (zero : ∀ i,f i = 0 → g i = 0) :
      diag E g = diag F (fun i => g i.val) := by
    unfold diag
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => f i ≠ 0)]
    have empty : (∑ i : {i // ¬ f i ≠ 0},g i.val • E i.val) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have eq : f i.val = 0 := not_not.mp i.property
      rw [zero i.val eq,zero_smul]
    rw [empty,add_zero]
  have direct := restrict f (fun _ e => e)
  have inverse := restrict (fun i => (f i)⁻¹) (fun i e => by rw [e,_root_.inv_zero])
  have transport {A B : Op X} (hA : A.PosSemidef) (hB : B.PosSemidef) (e : A = B) :
      powerAt hA (-1) = powerAt hB (-1) := by
    subst B
    rfl
  exact (transport _ _ direct).trans ((diag_inv sectors positive).trans inverse.symm)

end Holant.Pauli.Display
