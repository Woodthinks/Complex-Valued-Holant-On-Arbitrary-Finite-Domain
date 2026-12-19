import Holant.SixExpansion
import Holant.Coordinates
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Integer equations for collisions on three ket and three bra slots. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {I J A B : Type}

abbrev Equations (I : Type) := Set (Word I × Word I)

def score [AddCommGroup A] (x : I → A) (a : Word I) :=
  ∑ i, (x (a i).1 - x (a i).2)

def matrix (E : Equations I) (A : Type) [AddCommGroup A] : (I → A) →ₗ[ℤ] (E → A) :=
  { toFun := fun x e => score x e.val.1 - score x e.val.2
    map_add' := by
      intro x y
      funext e
      simp only [score,Pi.add_apply,add_sub_add_comm,sum_add_distrib]
    map_smul' := by
      intro n x
      funext e
      simp only [score,Pi.smul_apply,RingHom.id_apply,smul_sub,smul_sum] }

theorem matrix_comp (E : Equations I) [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : I → A) : matrix E B (f ∘ x) = f ∘ matrix E A x := by
  funext e
  simp [matrix,score,map_sum]

theorem rational_sol (E : Equations I) {x : I → ℝ} {v : E → ℤ}
    (h : matrix E ℝ x = fun e => (v e : ℝ)) :
    ∃ y : I → ℚ, matrix E ℚ y = fun e => (v e : ℚ) := by
  obtain ⟨f,_,hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ) (v := (1 : ℝ)) (by simp) 1
  refine ⟨f.toAddMonoidHom ∘ x,?_⟩
  rw [matrix_comp E f.toAddMonoidHom,h]
  funext e
  change f (v e : ℝ) = _
  rw [← zsmul_one, map_zsmul, hf,zsmul_one]

theorem integral_sol [Fintype I] (E : Equations I) {x : I → ℝ} {v : E → ℤ}
    (h : matrix E ℝ x = fun e => (v e : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ LinearMap.range (matrix E ℤ) := by
  obtain ⟨y,hy⟩ := rational_sol E h
  obtain ⟨d,hd,z,hz⟩ := Coordinates.clear_rationals y
  have hz' : Int.castAddHom ℚ ∘ z = d • y := by
    funext i
    simpa [zsmul_eq_mul] using hz i
  have he : matrix E ℤ z = d • v := by
    have hf := matrix_comp E (Int.castAddHom ℚ) z
    rw [hz',map_smul,hy] at hf
    funext e
    apply Int.cast_injective (α := ℚ)
    simpa [zsmul_eq_mul] using (congrFun hf e).symm
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd,?_⟩
  have hmem : d • v ∈ LinearMap.range (matrix E ℤ) := ⟨z,he⟩
  have hc : d.natAbs • v = |d| • v := by
    funext e
    simp
  rw [hc]
  rcases abs_choice d with ha|ha <;> rw [ha]
  · exact hmem
  rw [neg_smul]
  exact Submodule.neg_mem _ hmem

end Holant.Six
