import Holant.ClassicalIntrinsic
import Holant.ClassicalChart

/-!
# Tensor structure of the common slice space

The matched factorization of the retained state transfers to every
local component. Inside each parent register the slice space is the
entire matrix space on one factor tensored with a fixed positive,
trace-one diagonal on the other.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace ClassicalSum.Slice

variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]

def tensorMap (U : Matrix Z (A × B) ℂ) (T : Op B) : Op A →ₗ[ℂ] Op Z where
  toFun D := expand U (D ⊗ₖ T)
  map_add' D F := by rw [Matrix.add_kronecker,expand,Matrix.mul_add,Matrix.add_mul]; rfl
  map_smul' c D := by rw [Matrix.smul_kronecker,expand_scalar]; rfl

omit [Fintype Z] in
theorem tensorMap_apply (U : Matrix Z (A × B) ℂ) (T : Op B) (D : Op A) :
    tensorMap U T D = expand U (D ⊗ₖ T) := rfl

variable (M : Blocks X Y) (j : Fin M.n)

theorem unit_range :
    sector M j = LinearMap.range (tensorMap (chart M j) (beta M j)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,d⟩,rfl⟩
    exact ⟨Matrix.single a d 1,chart_spectator M j a d⟩
  rintro _ ⟨D,rfl⟩
  rw [Matrix.matrix_eq_sum_single D,map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  have he : Matrix.single a d (D a d) = D a d • Matrix.single a d (1 : ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,tensorMap_apply,chart_spectator]
  exact Submodule.smul_mem _ _ (unit_mem M j a d)

omit [Fintype Z] in
theorem pulled_range (U : Matrix X Z ℂ) :
    (sector M j).map (liftOp Uᴴ) =
      LinearMap.range (tensorMap (Uᴴ * chart M j) (beta M j)) := by
  rw [unit_range,← LinearMap.range_comp]
  congr 1
  ext D
  rw [LinearMap.comp_apply,lift_apply,tensorMap_apply,expand_comp,tensorMap_apply]

end Center

end Holant.Pauli

