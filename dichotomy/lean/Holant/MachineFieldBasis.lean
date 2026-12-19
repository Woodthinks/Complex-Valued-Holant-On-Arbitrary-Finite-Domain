import Holant.MachineFieldPresentation

/-!
# Existence of a valid multiplication tensor

Expanding a basis of the desired extension provides a witness.
The compiler will choose its own valid table by exhaustive search.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension
open Module
variable {K L : Type} {n : ℕ} [Field K] [Field L] [Algebra K L]

def constants (v : Basis (Fin n) K L) : Table n K :=
  (v.equivFun 1,fun i j => v.equivFun (v i * v j))

theorem product_repr (v : Basis (Fin n) K L) (a b : Vec n K) :
    v.equivFun.symm (product (constants v) a b) =
      v.equivFun.symm a * v.equivFun.symm b := by
  have e : product (constants v) a b =
      ∑ i, ∑ j, (a i * b j) • v.equivFun (v i * v j) := by
    ext k
    simp [constants,product,Finset.sum_apply]
  rw [e]
  simp only [map_sum,map_smul,LinearEquiv.symm_apply_apply]
  rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul])

def ofBasis (v : Basis (Fin n) K L) : Coordinates (constants v) L where
  decode := v.equivFun.symm.toEquiv
  zero := map_zero v.equivFun.symm
  one := v.equivFun.symm_apply_apply _
  plus := map_add v.equivFun.symm
  times := product_repr v
  base k := by
    change v.equivFun.symm (k • v.equivFun 1) = _
    rw [map_smul,LinearEquiv.symm_apply_apply,Algebra.smul_def,mul_one]

theorem exists_valid [FiniteDimensional K L] (h : Module.finrank K L = n) :
    ∃ t : Table n K, Valid t := by
  subst n
  let v := Module.finBasis K L
  exact ⟨constants v,(ofBasis v).valid⟩

end Holant.Oracle.Extension
