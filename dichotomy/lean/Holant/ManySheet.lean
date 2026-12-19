import Holant.ManyTurn

/-! Closing tensor powers by one sheet permutation per color. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Invariant Gauge
variable {C S D : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D]

abbrev Words (C S D : Type) := Word C S D

theorem power_unit (u : Compact C D) :
    power S (fun a => (u a).val) ∈ Matrix.unitaryGroup (Word C S D) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have he : whole u * star (whole u) = 1 := by
    unfold whole
    rw [← stack_star,← stack_mul]
    simp only [fun i => (u i).property.2]
    exact stack_one
  change stack (fun _ : S => whole u) * star (stack (fun _ : S => whole u)) = _
  rw [← stack_star,← stack_mul]
  simp only [he]
  exact stack_one

theorem body_turn (u : Compact C D) (t : S → Op C D) :
    stack (fun s => turn u (t s)) =
    power S (fun a => (u a).val) * stack t * star (power S (fun a => (u a).val)) := by
  simp only [turn,whole_inv,stack_mul,stack_star]
  rfl

def close (g : C → Equiv.Perm S) (t : S → Op C D) : ℂ :=
  ∑ x : Word C S D, stack t x (shuffle g x)

omit [Fintype D] [DecidableEq S] [DecidableEq C] in
theorem sheet_inv (g : C → Equiv.Perm S) :
    sheet D g⁻¹ = star (sheet D g) := by
  ext x y
  have he : shuffle g⁻¹ x = y ↔ shuffle g y = x := by
    constructor
    · rintro rfl
      rw [← shuffle_mul,inv_mul_cancel,shuffle_one]
    · rintro rfl
      exact shuffle_inv g y
  simp [sheet,he]

theorem trace_sheet (g : C → Equiv.Perm S) (Z : M (Word C S D)) :
    trace (Z * sheet D g⁻¹) = ∑ x, Z x (shuffle g x) := by
  rw [sheet_inv]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sheet, mul_ite]

theorem close_invariant (g : C → Equiv.Perm S) (u : Compact C D) (t : S → Op C D) :
    close g (fun s => turn u (t s)) = close g t := by
  unfold close
  rw [← trace_sheet, ← trace_sheet,body_turn,Matrix.trace_mul_cycle]
  let W := power S (fun a => (u a).val)
  have h : star W * W = 1 := (power_unit u (S := S)).1
  have he : W * sheet D g⁻¹ = sheet D g⁻¹ * W := power_commutes_sheet _ _
  change trace (sheet D g⁻¹ * (W * stack t) * star W) = _
  rw [← mul_assoc, ← he, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc,h,one_mul,Matrix.trace_mul_comm]

end Holant.Many
