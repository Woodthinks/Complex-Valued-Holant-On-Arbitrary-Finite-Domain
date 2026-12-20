import Holant.ClassicalUniformPrefixLeftCompression
import Holant.ClassicalInside

/-! A pure marginal forces a tensor factor, even when the other marginal
has proper support. The right marginal rank test uses only columns. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]


theorem pure_left_product {R : Op (X × Y)} (positive : R.PosSemidef)
    (norm : trace R = 1) (pure : (left R).rank = 1) :
    R = left R ⊗ₖ right R := by
  obtain ⟨n,V,T,_,iso,_,_,joint,first,rank⟩ := left_spectral_compression positive norm
  rw [pure] at rank
  subst n
  have second : right T = right R := by
    have h := Inside.right_expand iso (1 : Op Y) T
    rw [joint] at h
    simpa [expand] using h.symm
  have full : left T = 1 := by
    have h : trace (left T) = 1 := by rw [← expand_trace iso,first,left_trace,norm]
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    simpa [Matrix.trace] using h
  have factor : T = left T ⊗ₖ right T := by
    rw [full]
    ext ⟨i,y⟩ ⟨j,z⟩
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    simp [right]
  rw [factor,expand_pair,first,second] at joint
  simpa [expand] using joint.symm

theorem right_rank_of_slices {P : Op (X × Y)} (v : Y → ℂ)
    (all : ∀ w ∈ LinearMap.range P.mulVecLin, ∀ x : X,
      ∃ c : ℂ, (fun y => w (x,y)) = c • v) : (right P).rank ≤ 1 := by
  have entry (x : X) (z : Y) : ∃ c : ℂ, ∀ y,P (x,y) (x,z) = v y * c := by
    obtain ⟨c,h⟩ := all _ (LinearMap.mem_range_self P.mulVecLin (Pi.single (x,z) 1)) x
    refine ⟨c,fun y => ?_⟩
    simpa [mul_comm] using congrFun h y
  choose c hc using entry
  have eq : right P = Matrix.vecMulVec v (fun z => ∑ x,c x z) := by
    ext y z
    simp [right,Matrix.vecMulVec_apply,hc,Finset.mul_sum]
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

end Holant.Pauli.Change
