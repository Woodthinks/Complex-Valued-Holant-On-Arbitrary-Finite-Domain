import Holant.ChannelFlagRetainedProducts
import Holant.ChannelFlagWalkFlip

/-! A retained matrix is exactly the framed coefficient of a paired tensor, in either order. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Change
open scoped Classical

private theorem reverse_pair_frame {R : Type} [Fintype R] [DecidableEq R] {D₀ : R → Type}
    [∀ i,Fintype (D₀ i)] [∀ i,Nonempty (D₀ i)] [∀ i,DecidableEq (D₀ i)]
    {z : Config D₀ → ℂ} {i j : R} (Q : Change.Paired z i j)
    (L : Matrix (D₀ i) (D₀ i) ℂ) (R₀ : Matrix (D₀ j) (D₀ j) ℂ) :
    ∃ P : Change.Paired z j i,(L * Q.W * R₀ᵀ)ᵀ = R₀ * P.W * Lᵀ := by
  obtain ⟨P,eq⟩ := Change.Paired.reverse_step Q
  refine ⟨P,?_⟩
  rw [eq,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem directed_frame {R : Type} [Fintype R] [DecidableEq R] {Y : R → Type}
    [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)] [∀ i,DecidableEq (Y i)]
    {z : Config Y → ℂ} (d : Change.Ready z) (Q : d.Family)
    (L : ∀ i,Matrix (Y i) (Y i) ℂ) (p : d.Pairs)
    (M : ∀ b : Bool,Matrix (Y (d.tip p b)) (Y (d.tip p (!b))) ℂ)
    (first : M false = Change.Ready.Retained.moved Q L p)
    (last : M true = (M false)ᵀ) (b : Bool) :
    ∃ P : Change.Paired z (d.tip p b) (d.tip p (!b)),
      M b = L (d.tip p b) * P.W * (L (d.tip p (!b)))ᵀ := by
  cases b
  · exact ⟨Q p,first⟩
  · obtain ⟨P,eq⟩ := reverse_pair_frame (Q p) (L p.val.1) (L p.val.2)
    exact ⟨P,last.trans ((congrArg Matrix.transpose first).trans eq)⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
