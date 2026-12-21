import Framework.BinarySlide

/-! The space generated from branching columns under all binary words in both orientations. This is the least invariant space containing the seeds. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix PortSpan Structure
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

def Seed (x : D → ℂ) := ∃ i, 3 ≤ r i ∧ ∃ j y, x=slice (f i) j y

def Letter (A : Matrix D D ℂ) :=
  ∃ (i : I) (e : r i=2), A=matrix (f i) e ∨ A=(matrix (f i) e)ᵀ

def reachable := Submodule.span ℂ
  {x | ∃ (w : List (Matrix D D ℂ)), (∀ M ∈ w, Letter f M) ∧
    ∃ y, Seed f y ∧ x=w.prod *ᵥ y}

def Invariant (W : Submodule ℂ (D → ℂ)) :=
  ∀ M, Letter f M → ∀ x ∈ W, M *ᵥ x ∈ W

theorem seeded {x : D → ℂ} (h : Seed f x) : x ∈ reachable f :=
  Submodule.subset_span ⟨[],by simp,x,h,by simp⟩

theorem invariant : Invariant f (reachable f) := by
  intro M m x h
  induction h using Submodule.span_induction with
  | mem x u =>
    obtain ⟨w,k,y,t,rfl⟩ := u
    exact Submodule.subset_span ⟨M::w,by simp [m];exact k,y,t,by rw [List.prod_cons,mulVec_mulVec]⟩
  | zero => rw [mulVec_zero];exact (reachable f).zero_mem
  | add x y _ _ a b => rw [mulVec_add];exact (reachable f).add_mem a b
  | smul c x _ a => rw [mulVec_smul];exact (reachable f).smul_mem c a

theorem least {W : Submodule ℂ (D → ℂ)} (u : ∀ x, Seed f x → x ∈ W)
    (h : Invariant f W) : reachable f ≤ W := by
  apply Submodule.span_le.mpr
  rintro x ⟨w,k,y,t,rfl⟩
  change w.prod *ᵥ y ∈ W
  induction w with
  | nil => simpa using u y t
  | cons M w ih =>
    rw [List.prod_cons,← mulVec_mulVec]
    exact h _ (k _ List.mem_cons_self) _ (ih fun a b => k a (List.mem_cons_of_mem _ b))

omit [Fintype D] [DecidableEq D] in
theorem reversed_letter {A : Matrix D D ℂ} (u : Letter f A) : Letter f Aᵀ := by
  obtain ⟨i,e,h|h⟩ := u
  · exact ⟨i,e,.inr (by rw [h])⟩
  exact ⟨i,e,.inl (by rw [h,transpose_transpose])⟩

end Holant.Framework.Sliding
