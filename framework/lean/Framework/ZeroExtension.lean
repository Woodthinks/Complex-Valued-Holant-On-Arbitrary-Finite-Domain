import Framework.IteratedQuotient

/-! Embedding the original state set into a larger alphabet and extending by zero is a rectangular orthogonal change. An occurrence of an extra state vanishes at a vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.PortSpan
open Matrix Bond Structure

variable {D L I : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {r : I → ℕ} (f : (i : I) → Tensor D (r i))

variable (a : D ↪ L)

def pad : Matrix D L ℂ := Matrix.of fun i j => if a i=j then 1 else 0

omit [Fintype D] in
theorem isometry : pad a*(pad a)ᵀ=1 := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_eq_single (a i)]
  · by_cases h : i=j
    · subst j; simp [pad]
    simp [pad,h,Ne.symm h]
  intro k h
  simp [pad,Ne.symm h]

theorem extend : EqualOnGraphs f (change f (pad a)) :=
  fun G => (holographic G f _ (isometry a)).symm

omit [DecidableEq D] [Fintype L] in
theorem inside (i : I) (x : Fin (r i) → D) :
    change f (pad a) i (a ∘ x)=f i x := by
  unfold change
  rw [Fintype.sum_eq_single x]
  · simp [pad]
  intro y t
  obtain ⟨j,u⟩ := Function.ne_iff.mp t
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pad,u]),mul_zero]

omit [DecidableEq D] [Fintype L] in
theorem outside (i : I) (x : Fin (r i) → L) (j : Fin (r i))
    (h : x j ∉ Set.range a) : change f (pad a) i x=0 := by
  apply Finset.sum_eq_zero
  intro y _
  have n : a (y j) ≠ x j := fun e => h ⟨_,e⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pad,n]),mul_zero]

end Holant.Framework.PortSpan
