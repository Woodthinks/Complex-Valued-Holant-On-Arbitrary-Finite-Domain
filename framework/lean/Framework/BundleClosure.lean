import Framework.SeparateHull
import Framework.WiredBundles

/-! Independent wiring extends from ordinary units to the projective algebraic group. In equality coordinates the anti-involution on this group is transposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix Rows Interpolation

variable {I B D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {X Y : I → Matrix (B → D) (B → D) ℂ}

theorem closed (σ : Equiv.Perm I) (k : ∀ i, X i ∈ boundary (Cut.transfers F B)) :
    flat σ X ∈ boundary (Cut.transfers F (I × B)) := by
  let S := scaling (tab '' (units (Cut.transfers F B) : Set (Matrix (B → D) (B → D) ℂ)))
  let T := scaling (tab '' (units (Cut.transfers F (I × B)) : Set (Matrix (I × B → D) (I × B → D) ℂ)))
  let f := fun x : I → (B → D) × (B → D) → ℂ => tab (flat σ (fun i => mat (x i)))
  change f (fun i => tab (X i)) ∈ hull T
  refine separate (S := fun _ => S) f ?_ ?_ _ k
  · intro x i p
    refine Regular.prod (w := fun v j => Function.update x i v j
      (fun b => p.1 (j,b),fun b => p.2 (σ j,b))) ?_
    intro j
    by_cases e : j=i
    · subst j; simp only [Function.update_self];exact Regular.var _
    simp only [Function.update_of_ne e];exact Regular.const _
  intro x h
  have r (i : I) : ∃ a : ℂ, ∃ A ∈ units (Cut.transfers F B), x i=a • tab A := by
    obtain ⟨a,_,⟨A,m,rfl⟩,w⟩ := h i
    exact ⟨a,A,m,w.symm⟩
  choose c M y e using r
  apply subset_hull
  refine ⟨∏ i, c i,_,⟨_,show flat σ M ∈ units (Cut.transfers F (I × B))
    from actual σ y,rfl⟩,?_⟩
  have p : (fun i => mat (x i))=(fun i => c i • M i) := by
    funext i;rw [e];rfl
  unfold f
  rw [p]
  unfold flat
  rw [scale]
  rfl

theorem adjoint {A : Matrix (B → D) (B → D) ℂ}
    (h : A ∈ units (completed (Cut.transfers F B))) :
    Aᵀ ∈ units (completed (Cut.transfers F B)) := by
  refine ⟨closed_transpose (S := Cut.transfers F B) ?_ h.1,(Matrix.isUnit_transpose A).mpr h.2⟩
  rintro _ ⟨G,rfl⟩
  exact ⟨Cut.reverse G,Cut.transpose G⟩

end Holant.Framework.Bundles
