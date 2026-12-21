import Holant.SchurWeyl
import Holant.Overlap

/-! The matrix representation of independent tensor labels on the same
set of sheets. Contracting against a permutation matrix closes the diagram
by the two permutations of the sheets. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Matrix Gauge

variable {D S X : Type} [Fintype S]

def stack (V : S → M X) : M (S → X) := Matrix.of fun x y => ∏ s, V s (x s) (y s)

theorem stack_mul [Fintype X] [DecidableEq S] (V W : S → M X) :
    stack (fun s => V s * W s) = stack V * stack W := by
  ext x y
  simp only [stack, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem stack_star (V : S → M X) :
    stack (fun s => star (V s)) = star (stack V) := by
  ext x y
  simp only [stack,Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,star_prod]

theorem stack_one [DecidableEq X] : stack (fun _ : S => (1 : M X)) = 1 := by
  ext x y
  simp only [stack,Matrix.of_apply,Matrix.one_apply,Fintype.prod_ite_zero,
    Finset.prod_const_one,← funext_iff]

def merge (x y : Bool → D) (p : Port) := if p.2 then y p.1 else x p.1

def mergeEquiv : ((Bool → D) × (Bool → D)) ≃ (Port → D) where
  toFun p := merge p.1 p.2
  invFun z := (fun a => z (a,false),fun a => z (a,true))
  left_inv _ := rfl
  right_inv z := by funext p; rcases p with ⟨a,_|_⟩ <;> rfl

def op (T : Four D) : M (Bool → D) := Matrix.of fun x y => T (merge x y)

def body (t : S → Four D) : M (Word Bool S D) := stack (fun s => op (t s))

variable [Fintype D] [DecidableEq D]

def singleUnit (u : K D) : M (Bool → D) := stack (fun a => (u a).val)

theorem op_rotate (u : K D) (T : Four D) :
    op (rotate u T) = singleUnit u * op T * star (singleUnit u) := by
  ext x y
  change (∑ z : Port → D, T z * ∏ p, kernel (fun a => unit (u a)) p (merge x y p) (z p)) = _
  rw [← mergeEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul,
    Fintype.prod_prod_type,Fintype.prod_bool,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [singleUnit,stack,op,Matrix.of_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Fintype.prod_bool,star_mul]
  change T (merge j i) *
     ((star (u true (y true) (i true)) * star (u false (y false) (i false))) *
      (u true (x true) (j true) * u false (x false) (j false))) = _
  ring

variable [DecidableEq S]

theorem power_unit (u : K D) :
    power S (fun a => (u a).val) ∈ Matrix.unitaryGroup (Word Bool S D) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have he : singleUnit u * star (singleUnit u) = 1 := by
    unfold singleUnit
    rw [← stack_star,← stack_mul]
    simp only [fun i => (u i).property.2]
    exact stack_one
  change stack (fun _ : S => singleUnit u) * star (stack (fun _ : S => singleUnit u)) = _
  rw [← stack_star,← stack_mul]
  simp only [he]
  exact stack_one

theorem body_rotate (u : K D) (t : S → Four D) :
    body (fun s => rotate u (t s)) =
    power S (fun a => (u a).val) * body t * star (power S (fun a => (u a).val)) := by
  unfold body
  simp only [op_rotate,stack_mul,stack_star]
  rfl

def close (g : Bool → Equiv.Perm S) (t : S → Four D) : ℂ :=
  ∑ x : Word Bool S D, body t x (shuffle g x)

omit [DecidableEq D] in
theorem close_uniform (g : Bool → Equiv.Perm S) (T : Four D) :
    close g (fun _ => T) = Wiring.coverSum g T := by
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun s _ => congrArg T ?_
  funext p
  rcases p with ⟨a,_|_⟩ <;> rfl

omit [Fintype D] [DecidableEq S] in
theorem sheet_inv (g : Bool → Equiv.Perm S) :
    sheet D g⁻¹ = star (sheet D g) := by
  ext x y
  have he : shuffle g⁻¹ x = y ↔ shuffle g y = x := by
    constructor
    · rintro rfl
      rw [← shuffle_mul,inv_mul_cancel,shuffle_one]
    · rintro rfl
      exact shuffle_inv g y
  simp [sheet,he]

theorem trace_sheet (g : Bool → Equiv.Perm S) (C : M (Word Bool S D)) :
    trace (C * sheet D g⁻¹) = ∑ x, C x (shuffle g x) := by
  rw [sheet_inv]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sheet, mul_ite]

theorem close_invariant (g : Bool → Equiv.Perm S) (u : K D) (t : S → Four D) :
    close g (fun s => rotate u (t s)) = close g t := by
  unfold close
  rw [← trace_sheet, ← trace_sheet,body_rotate,Matrix.trace_mul_cycle]
  let W := power S (fun a => (u a).val)
  have h : star W * W = 1 := (power_unit u (S := S)).1
  have he : W * sheet D g⁻¹ = sheet D g⁻¹ * W := power_commutes_sheet _ _
  change trace (sheet D g⁻¹ * (W * body t) * star W) = _
  rw [← mul_assoc, ← he, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc,h,one_mul,Matrix.trace_mul_comm]

end Holant.Invariant
