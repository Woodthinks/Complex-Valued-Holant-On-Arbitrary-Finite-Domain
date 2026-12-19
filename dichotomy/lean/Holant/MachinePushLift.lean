import Holant.MachinePushing
import Holant.MachineTraceRead
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Base change of a transported matrix space

The push equations are linear in the two unknowns. A solution over
an extension therefore yields a base-field solution after applying
any ground-linear functional to its coordinates. No finiteness of
the extension is used, so the ambient field may be an algebraic closure.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

open Matrix
open scoped Kronecker
variable {A B C k L : Type} [Field k] [Field L] [Algebra k L]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Supported (F : Matrix (A × B) C k) (P D : Matrix A A k) := D * P = D ∧ Pushed F D

namespace Supported
local notation "ι" => (algebraMap k L)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem pull_right (D : Matrix A B L) (M : Matrix B C k) (f : Module.Dual k L) :
    (D * M.map ι).map f = D.map f * M := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem pull_left (D : Matrix A B k) (M : Matrix B C L) (f : Module.Dual k L) :
    (D.map ι * M).map f = D * M.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Algebra.smul_def,map_smul,smul_eq_mul]

omit [Fintype A] [Fintype B] [DecidableEq A] [Algebra k L] in
theorem right_identity (M : Matrix A A L) (f : L → k) (f0 : f 0 = 0) :
    (M ⊗ₖ (1 : Matrix B B L)).map f = M.map f ⊗ₖ (1 : Matrix B B k) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : b = c <;> simp [h,f0]

omit [Fintype A] [Fintype B] [DecidableEq B] [Algebra k L] in
theorem left_identity (M : Matrix B B L) (f : L → k) (f0 : f 0 = 0) :
    ((1 : Matrix A A L) ⊗ₖ M).map f = (1 : Matrix A A k) ⊗ₖ M.map f := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i = j <;> simp [h,f0]

variable {F : Matrix (A × B) C k} {P : Matrix A A k}

theorem down {D : Matrix A A L} (h : Supported (F.map ι) (P.map ι) D) (f : Module.Dual k L) :
    Supported F P (D.map f) := by
  obtain ⟨r,E,s⟩ := h
  have hr := congrArg (fun M : Matrix A A L => M.map f) r
  have hs := congrArg (fun M : Matrix (A × B) C L => M.map f) s
  rw [pull_right] at hr
  rw [pull_right,pull_right,right_identity _ f (map_zero _),left_identity _ f (map_zero _)] at hs
  exact ⟨hr,E.map f,hs⟩

theorem up {D : Matrix A A k} (h : Supported F P D) :
    Supported (F.map ι) (P.map ι) (D.map ι) := by
  obtain ⟨r,E,s⟩ := h
  have hr := congrArg (fun M : Matrix A A k => M.map ι) r
  have hs := congrArg (fun M : Matrix (A × B) C k => M.map ι) s
  rw [Matrix.map_mul] at hr
  rw [Matrix.map_mul,Matrix.map_mul,right_identity _ ι (map_zero _),
    left_identity _ ι (map_zero _)] at hs
  exact ⟨hr,E.map ι,hs⟩

end Supported
end Holant.Oracle.Chart
