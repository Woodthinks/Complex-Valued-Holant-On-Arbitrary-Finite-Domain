import Holant.ResidueTerminalLocalUnit
import Holant.ClassicalRouteSlotSpinUnit
import Holant.MachineRouteBridgeGauge

/-! Two integral descriptions of one local native factor differ by
one integral unit independent of the slot letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Descent Oracle.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {A K : Type} [Fintype A] [DecidableEq A] [Field K] (ν : Place K)

omit [Fintype A] [DecidableEq A] in
theorem local_unit_ratio_reference (f : A → ℂ) (live : ∀ x,f x ≠ 0)
    (h k : A → ν.Aˣ) (r s : A)
    (hvalue : ∀ x,ν.A.subtype (h x).val = f x / f r)
    (kvalue : ∀ x,ν.A.subtype (k x).val = f x / f s) :
    ∀ x,h x = h s * k x := by
  intro x
  apply Units.ext
  apply ν.A.subtype_injective
  simp only [Units.val_mul,map_mul,hvalue,kvalue]
  field_simp [live r,live s]

omit [Fintype A] in
/-- The diagonal units in two normalizations differ by one common
unit in the valuation ring, hence also by one unit after reduction. -/
theorem local_unit_ratio_diagonal (f : A → ℂ) (live : ∀ x,f x ≠ 0)
    (h k : A → ν.Aˣ) (r s : A)
    (hvalue : ∀ x,ν.A.subtype (h x).val = f x / f r)
    (kvalue : ∀ x,ν.A.subtype (k x).val = f x / f s) :
    Matrix.diagonal (fun x => ν.reduce (h x).val) =
      ν.reduce (h s).val • Matrix.diagonal (fun x => ν.reduce (k x).val) := by
  have eq := local_unit_ratio_reference ν f live h k r s hvalue kvalue
  ext x y
  by_cases same : x = y
  · subst y
    simp [eq x]
  · simp [same]

omit [Fintype A] in
/-- A common place-unit scalar disappears from the reciprocal stack
used by a route slot, before and after reduction. -/
theorem unit_diagonal_stack_projective (h k : A → Kˣ) (c : Kˣ)
    (same : ∀ x,h x = c * k x) :
    stack (Matrix.diagonal (fun x => (((h x)⁻¹ : Kˣ) : K)))
        (Matrix.diagonal (fun x => ((h x : Kˣ) : K))) =
      stack (Matrix.diagonal (fun x => (((k x)⁻¹ : Kˣ) : K)))
        (Matrix.diagonal (fun x => ((k x : Kˣ) : K))) := by
  let v : K := (c : K)
  have live : v ≠ 0 := Units.ne_zero c
  have direct : Matrix.diagonal (fun x => ((h x : Kˣ) : K)) =
      v • Matrix.diagonal (fun x => ((k x : Kˣ) : K)) := by
    ext x y
    by_cases eq : x = y
    · subst y
      simp [same x,v,Units.val_mul]
    · simp [eq]
  have reverse : Matrix.diagonal (fun x => (((h x)⁻¹ : Kˣ) : K)) =
      v⁻¹ • Matrix.diagonal (fun x => (((k x)⁻¹ : Kˣ) : K)) := by
    ext x y
    by_cases eq : x = y
    · subst y
      simp [same x,v,Units.val_mul,Units.val_inv_eq_inv_val,mul_comm]
    · simp [eq]
  rw [direct,reverse]
  exact between_projective_scale (Matrix.diagonal (fun x => (((k x)⁻¹ : Kˣ) : K)))
    (Matrix.diagonal (fun x => ((k x : Kˣ) : K))) v live

omit [Fintype A] in
theorem unit_diagonal_stack_projective_reverse (h k : A → Kˣ) (c : Kˣ)
    (same : ∀ x,h x = c * k x) :
    stack (Matrix.diagonal (fun x => ((h x : Kˣ) : K)))
        (Matrix.diagonal (fun x => (((h x)⁻¹ : Kˣ) : K))) =
      stack (Matrix.diagonal (fun x => ((k x : Kˣ) : K)))
        (Matrix.diagonal (fun x => (((k x)⁻¹ : Kˣ) : K))) := by
  have inverse (x : A) : (h x)⁻¹ = c⁻¹ * (k x)⁻¹ := by rw [same x,_root_.mul_inv_rev,mul_comm]
  simpa using unit_diagonal_stack_projective (fun x => (h x)⁻¹)
    (fun x => (k x)⁻¹) c⁻¹ inverse

end Holant.Oracle.Chart.Transfer
