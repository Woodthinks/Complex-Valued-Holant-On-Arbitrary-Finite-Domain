import Framework.Regular

/-! The right-translation commutant in regular coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework
open Matrix

namespace Translation
variable {I : Type} [Group I] [Fintype I] [DecidableEq I]

def left (a : I) : Matrix I I ℂ := Matrix.of fun x y => if x = a*y then 1 else 0
def right (a : I) : Matrix I I ℂ := Matrix.of fun x y => if x = y*a then 1 else 0

theorem left_entry (M : Matrix I I ℂ) (a x y : I) :
    (right a * M) x y = M (x*a⁻¹) y := by
  simp [Matrix.mul_apply,right, ← mul_inv_eq_iff_eq_mul,ite_mul]

theorem right_entry (M : Matrix I I ℂ) (a x y : I) :
    (M * right a) x y = M x (y*a) := by
  simp [Matrix.mul_apply,right,mul_ite]

theorem commute (a b : I) : left a * right b = right b * left a := by
  ext i j
  rw [left_entry,right_entry]
  simp only [left,of_apply,mul_inv_eq_iff_eq_mul,mul_assoc]

theorem commutant (M : Matrix I I ℂ) :
    (∀ b, M*right b = right b*M) ↔ ∃ c : I → ℂ, ∑ a, c a • left a = M := by
  constructor
  · intro h
    refine ⟨fun x => M x 1,?_⟩
    ext i j
    have e := congrFun (congrFun (h j) i) 1
    rw [right_entry,left_entry,one_mul] at e
    simp [Matrix.sum_apply,left, ← mul_inv_eq_iff_eq_mul,mul_ite,e]
  · rintro ⟨c,rfl⟩ b
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,commute]

end Translation

namespace CapBasis
open Translation
variable {D I C : Type} [Fintype D] [Group I] [Fintype I] [DecidableEq I]
  (B : CapBasis ℂ D I) (X : C → Matrix D D ℂ)
  (e : Matrix (D × D) (D × D) ℂ ≃ₗ[ℂ] Matrix I I ℂ)

/-- Condition (iii) in any coordinates identifying the doubled
representatives with the left regular matrices. -/
theorem in_regular_coordinates (h : ∀ i, e (sharp (B.L i)) = left i)
    (M : Matrix (D × D) (D × D) ℂ) :
    M ∈ B.diagonalSpace ↔ ∀ b, e M*right b = right b*e M := by
  rw [commutant,diagonalSpace,Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← e.injective.eq_iff]
  simp only [map_sum,map_smul,Function.comp_apply,h]

theorem commutant_test (h : ∀ i, e (sharp (B.L i)) = left i)
    (supply : B.Supplied X) :
    Module.finrank ℂ (doubled X) = Fintype.card D ^ 2 ↔
    ∀ M ∈ doubled X, ∀ b, e M*right b = right b*e M := by
  simp only [← B.in_regular_coordinates e h]
  constructor
  · intro hd
    have he := Submodule.eq_of_le_of_finrank_eq (B.supplied_le X supply)
      (B.diagonal_dimension.trans hd.symm)
    exact fun _ hx => he.symm ▸ hx
  · intro hv
    have he : doubled X = B.diagonalSpace := le_antisymm
      (fun _ ht => hv _ ht) (B.supplied_le X supply)
    rw [he,B.diagonal_dimension]

end CapBasis
end Holant.Framework
