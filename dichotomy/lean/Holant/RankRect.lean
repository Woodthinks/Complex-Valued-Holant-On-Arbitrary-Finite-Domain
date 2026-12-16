import Holant.RankTransform
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Algebraic coordinates of inclusions, retractions and tensor products.
The field of the original monoid is enlarged exactly once for a fixed
rectangular pair. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Matrix
open scoped Kronecker
variable {X Y Z U : Type}

def Entries (M : Matrix X Y ℂ) := ∀ i j, IsAlgebraic ℚ (M i j)

namespace Entries
variable {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}

theorem product [Fintype Y] (h : Entries M) (g : Entries N) : Entries (M*N) := by
  intro i j
  rw [← mem_algebraicClosure_iff,Matrix.mul_apply]
  exact sum_mem fun k _ => mem_algebraicClosure_iff.mpr ((h i k).mul (g k j))

theorem pair {L : Matrix Z U ℂ} (h : Entries M) (g : Entries L) : Entries (M ⊗ₖ L) :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)

theorem adj (h : Entries M) : Entries Mᴴ := by
  intro i j
  exact IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (h j i)

theorem field [Fintype X] [Fintype Y] (h : Entries M) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ i j, M i j ∈ K := by
  let J := Set.range (Holant.Interpolation.tab M)
  let : Finite J := (Set.finite_range _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ J,?_,fun i j => IntermediateField.subset_adjoin ℚ J ⟨(i,j),rfl⟩⟩
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact (h i j).isIntegral

end Entries

variable [Fintype X] [Fintype Y] [DecidableEq X]
variable {E : Matrix Y X ℂ} {L : Matrix X Y ℂ}

omit [DecidableEq X] in
theorem common_compress {S : Set (Mat Y)} (h : Common S) (he : Entries E) (hl : Entries L) :
    Common ((fun M => L*M*E) '' S) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨B,hB,b⟩ := he.field
  obtain ⟨C,hC,c⟩ := hl.field
  let : FiniteDimensional ℚ ↥(B ⊔ C) := IntermediateField.finiteDimensional_sup _ _
  let D := K ⊔ (B ⊔ C)
  refine ⟨D,IntermediateField.finiteDimensional_sup _ _,?_⟩
  have kb : B ≤ D := le_sup_left.trans le_sup_right
  have kc : C ≤ D := le_sup_right.trans le_sup_right
  have kk : K ≤ D := le_sup_left
  rintro _ ⟨M,hM,rfl⟩ i j
  simp only [Matrix.mul_apply]
  exact D.sum_mem fun u _ => D.mul_mem (D.sum_mem fun v _ =>
    D.mul_mem (kc (c i v)) (kk (h M hM v u))) (kb (b u j))

theorem transfer_transform (e : L*E = 1) (he : Entries E) (hl : Entries L) :
    Transform (fun M : Mat X => E*M*L) := by
  constructor
  · intro M N
    rw [Matrix.mul_assoc (E*M) L,← Matrix.mul_assoc L,← Matrix.mul_assoc L,e,one_mul]
    simp only [Matrix.mul_assoc]
  · exact fun M hm => Entries.product (he.product hm) hl
  intro S M hm
  apply Holant.Interpolation.right_cone L _ (Holant.Interpolation.left_cone E
    (T := Holant.Interpolation.tab '' ((fun G => E*G) '' S)) ?_ hm)
  · rintro _ ⟨_,⟨A,ha,rfl⟩,eq⟩
    rw [← Holant.Interpolation.tab_inj eq]
    exact Holant.Interpolation.subset_cone _ ⟨_,⟨A,ha,rfl⟩,rfl⟩
  · rintro _ ⟨A,ha,eq⟩
    rw [← Holant.Interpolation.tab_inj eq]
    exact Holant.Interpolation.subset_cone _ ⟨_,⟨A,ha,rfl⟩,rfl⟩

end Holant.Rank
