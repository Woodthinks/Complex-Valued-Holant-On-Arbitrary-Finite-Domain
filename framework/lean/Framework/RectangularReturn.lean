import Framework.BoundaryProducts
import Framework.RankQuery

/-! An ordinary return through the opposite side of a rectangular signature matrix gives an ordinary transfer on the first bundle. A symmetric return has a single-state-space compression at the exact rank of the product. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework.Rectangular
open Matrix

variable {B : Bool → Type} {D : Type} [Fintype D] [DecidableEq D]
variable [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] {F : Alphabet D}
variable (W : Diagram F (Sigma B)) {C : Matrix (B true → D) (B true → D) ℂ}

theorem returning (c : C ∈ Cut.ordinary F (B true)) :
    matrix W*C*(matrix W)ᵀ ∈ Cut.ordinary F (B false) := by
  obtain ⟨H,rfl⟩ := c
  let T := Glue.rename W (order B)
  let M := Glue.rename (Cut.reverse H) (ports _)
  refine ⟨Glue.rename (Glue.join T (Glue.join M T)) (ports _).symm,?_⟩
  rw [bind,pair,pair]
  unfold T M
  rw [reverse,disjoin,Cut.transpose,transpose_transpose,transpose_transpose,Matrix.mul_assoc]

theorem compression_return (c : C ∈ Cut.ordinary F (B true)) (s : Cᵀ=C)
    {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {r : I → ℕ} (G : Wiring r V E Empty)
    (H : (i : I) → Diagram F (Fin (r i) × B false)) :
    let M := matrix W*C*(matrix W)ᵀ
    ∃ U : Matrix (B false → D) (Fin M.rank) ℂ, U*Uᵀ=M ∧
      ∃ w, BundledEdges.Reconstruction G H U 1 w := by
  let M := matrix W*C*(matrix W)ᵀ
  have q : Mᵀ=M := by
    unfold M
    rw [transpose_mul,transpose_transpose,transpose_mul,s,Matrix.mul_assoc]
  obtain ⟨U,u,k⟩ := BundledEdges.symmetric_factor G H q
  obtain ⟨w,a⟩ := BundledEdges.ordinary (returning W c)
  exact ⟨U,u,w,k _ _ (a _)⟩

end Holant.Framework.Rectangular
