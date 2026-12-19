import Holant.ManyBalance

/-! Unitary changes on the colors preserve the moment equations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Gauge Invariant

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def whole (u : Compact C D) := stack (fun a => (u a).val)

omit [DecidableEq C] in
theorem whole_one : whole (1 : Compact C D) = 1 := stack_one

theorem whole_mul (u v : Compact C D) : whole (u*v) = whole u * whole v :=
  stack_mul _ _

omit [DecidableEq C] in
theorem whole_inv (u : Compact C D) : whole u⁻¹ = star (whole u) :=
  stack_star _

theorem cancel (u : Compact C D) : whole u⁻¹ * whole u = 1 := by
  rw [← whole_mul,inv_mul_cancel,whole_one]

theorem unitaries (u : Compact C D) : star (whole u) * whole u = 1 := by
  rw [← whole_inv,cancel]

def turn (u : Compact C D) (T : Op C D) := whole u * T * whole u⁻¹

theorem turn_one (T : Op C D) : turn 1 T = T := by
  rw [turn,inv_one,whole_one,one_mul,mul_one]

theorem turn_mul (u v : Compact C D) (T : Op C D) : turn (u*v) T = turn u (turn v T) := by
  simp only [turn,whole_mul,_root_.mul_inv_rev,mul_assoc]

theorem turn_inv (u : Compact C D) (T : Op C D) : turn u⁻¹ (turn u T) = T := by
  rw [← turn_mul,inv_mul_cancel,turn_one]

theorem turn_product (u : Compact C D) (T R : Op C D) :
    turn u (T*R) = turn u T * turn u R := by
  unfold turn
  simp only [mul_assoc,← mul_assoc (whole u⁻¹) (whole u),cancel,one_mul]

theorem pair_turn (u : Compact C D) (T R : Op C D) :
    pair (turn u T) (turn u R) = pair T R := by
  have e : (turn u T)ᴴ = turn u Tᴴ := by simp only [turn,whole_inv,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
  rw [pair_eq,e,← turn_product,pair_eq,turn,trace_mul_comm,← mul_assoc,cancel,one_mul]

theorem pair_move (u : Compact C D) (T R : Op C D) :
    pair T (turn u R) = pair (turn u⁻¹ T) R := by
  rw [← pair_turn u⁻¹,turn_inv]

theorem norm_turn (u : Compact C D) (T : Op C D) :
    normSq (turn u T) = normSq T := by
  exact Complex.ofReal_injective (by rw [← pair_self,← pair_self,pair_turn])

theorem turn_slot (u : Compact C D) (a : C) (B : M D) :
    turn u (slot a B) = slot a ((u a).val * B * star (u a).val) := by
  rw [turn,whole_inv]
  simp only [whole,slot,← stack_star,← stack_mul]
  congr 1
  funext c
  by_cases h : c = a
  · simp only [h,Function.update_self]
  simp only [Function.update_of_ne h,mul_one,(u c).property.2]

theorem turn_balanced {T : Op C D} (h : Balanced T) (u : Compact C D) :
    Balanced (turn u T) := by
  intro a B
  have e : stress T (turn u⁻¹ (slot a B)) = 0 := by rw [turn_slot];exact h _ _
  rw [stress,← pair_turn u,show ∀ A E, turn u (A - E) = turn u A - turn u E from
    fun A E => by simp only [turn,mul_sub,sub_mul],turn_product,turn_product,← turn_mul,
    mul_inv_cancel,turn_one] at e
  exact e

omit [DecidableEq C] in
theorem whole_cont : Continuous (whole (C := C) (D := D)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetProd _ (fun a _ =>
    (continuous_subtype_val.comp (continuous_apply a)).matrix_elem _ _)

theorem turn_cont (T : Op C D) : Continuous (fun u => turn u T) :=
  (whole_cont.mul continuous_const).mul (whole_cont.comp continuous_inv)

end Holant.Many
