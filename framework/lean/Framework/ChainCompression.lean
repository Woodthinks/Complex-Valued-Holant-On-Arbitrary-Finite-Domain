import Framework.TransportMetric
import Framework.ShortDimension
import Framework.Symmetric
import Framework.BundleBridge

/-! One fixed matrix suffices to express the smaller equality-coordinate problem. Its number of columns is the number of length-one chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
variable (J : Chains D) {A : Matrix L L ℂ} (U : Matrix L D ℂ) (R : Matrix D L ℂ)
variable (u : U*R=1) (v : R*U=1) (a : A*U=U*shift J) (s : Aᵀ=A)
include u v a s

theorem short_factor :
    ∃ (n : ℕ) (H : Matrix (Short J) (Fin n) ℂ), n=Fintype.card (Short J) ∧
      H*Hᵀ=restrict J (R*Rᵀ) := by
  have t : (restrict J (R*Rᵀ))ᵀ=restrict J (R*Rᵀ) := by
    change restrict J ((R*Rᵀ)ᵀ)=_
    rw [transpose_mul,transpose_transpose]
  obtain ⟨H,h,_⟩ := Rank.symmetric t
  have k := inverse J (adjoint U a s) (inverse_adjoint U R u v a s) (forms U R u v)
  have l : IsUnit (restrict J (R*Rᵀ)) := ⟨⟨_,_,mul_eq_one_comm.mp k,k⟩,rfl⟩
  exact ⟨_,H,Matrix.rank_of_isUnit _ l,h⟩

variable {I : Type} {r : I → ℕ} (f : (i : I) → Tensor L (r i))
variable (h : ∀ i, 2 ≤ r i → Slides A (f i))

include h in
theorem shorter :
    ∃ (n : ℕ) (Y : Matrix L (Fin n) ℂ), n=Fintype.card (Short J) ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
        (G : Wiring r V E Empty), Branch G →
        G.eval f Empty.elim=G.eval (change f Y) Empty.elim := by
  obtain ⟨n,H,t,k⟩ := short_factor J U R u v a s
  let X := U.submatrix id (fun x : Short J => x.val)
  refine ⟨n,X*H,t,?_⟩
  intro V E _ _ _ G l
  have b (i : I) (j : 2 ≤ r i) : Slides (shift J) (change f U i) := slides U a _ (h i j)
  rw [← transport U R u G f,eliminates J G (change f U) b l (inverse_adjoint U R u v a s),
    ← BundledEdges.twice,transfer,k]
  rfl

end Holant.Framework.Sliding
