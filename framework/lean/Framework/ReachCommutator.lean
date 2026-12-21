import Framework.ReachStages

/-! The commutator vanishes on the binary orbit of every branching column. Full reachability alone then forces the entire sliding space to commute. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

structure Centre (A : Matrix D D ℂ) : Prop where
  symm : Aᵀ=A
  slide : ∀ i, 2 ≤ r i → Slides A (f i)

variable {f} {A B : Matrix D D ℂ} (a : Centre f A) (b : Centre f B)
include a

theorem Centre.letter {M : Matrix D D ℂ} (u : Letter f M) : Commute A M := by
  obtain ⟨i,t,k⟩ := u
  have p := reversed (f i) t a.symm (a.slide i (by omega))
  rcases k with rfl|rfl
  · exact p.1
  exact p.2

theorem Centre.path (w : List (Matrix D D ℂ)) (t : ∀ M ∈ w, Letter f M) :
    Commute A w.prod :=
  Commute.list_prod_right _ _ fun _ q => a.letter (t _ q)

include b

theorem Centre.agree (x : D → ℂ) (t : x ∈ reachable f) :
    (A*B) *ᵥ x=(B*A) *ᵥ x := by
  induction t using Submodule.span_induction with
  | mem x u =>
    obtain ⟨w,h,y,⟨i,k,j,z,rfl⟩,rfl⟩ := u
    have p := a.path w h
    have q := b.path w h
    have l := commute_column (f i) (a.slide i (by omega)) (b.slide i (by omega)) a.symm b.symm k j z
    rw [mulVec_mulVec,(p.mul_left q).eq,← mulVec_mulVec,l,
      mulVec_mulVec,← (q.mul_left p).eq,← mulVec_mulVec]
  | zero => rw [mulVec_zero,mulVec_zero]
  | add _ _ _ _ p q => rw [mulVec_add,mulVec_add,p,q]
  | smul d _ _ p => rw [mulVec_smul,mulVec_smul,p]

theorem Centre.commute (z : reachable f=⊤) : Commute A B := by
  apply Matrix.mulVec_injective
  exact funext fun x => a.agree b x (by rw [z];trivial)

end Holant.Framework.Sliding
