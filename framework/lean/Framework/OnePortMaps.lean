import Framework.PatternChange

/-! Acting at one port is multiplication by the matrix on the corresponding column of the flattening, with all other ports held fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace Holant.Framework.PortSpan
open Incidence Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
variable (f : Tensor D n)

def slice (i : Fin n) (y : Fin n → D) : D → ℂ :=
  fun d => f (Function.update y i d)

def atSite (i : Fin n) (M : Matrix D D ℂ) :=
  Function.update (fun _ : Fin n => (1 : Matrix D D ℂ)) i M

theorem one_site (i : Fin n) (M : Matrix D D ℂ) (y : Fin n → D) :
    localize f (atSite i Mᵀ) y=(M *ᵥ slice f i y) (y i) := by
  symm
  apply Fintype.sum_of_injective (Function.update y i)
    (fun x z e => by simpa using congrFun e i)
  · intro x a
    obtain ⟨j,k,t⟩ : ∃ j, j≠i ∧ x j≠y j := by
      by_contra! h
      apply a
      refine ⟨x i,?_⟩
      funext j
      by_cases e : j=i
      · subst j; simp
      rw [Function.update_of_ne e,h j e]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) ?_,mul_zero]
    simp [atSite,k,t]
  intro d
  rw [Fintype.prod_eq_single i]
  · simp [atSite,slice,mul_comm]
  intro j e
  simp [atSite,e]

omit [Fintype D] [DecidableEq D] in
theorem update_column (i : Fin n) (y : Fin n → D) : slice f i y (y i)=f y := by
  simp [slice]

theorem unchanged : localize f (fun _ => (1 : Matrix D D ℂ))=f := by
  funext x
  unfold localize
  rw [Fintype.sum_eq_single x]
  · simp
  intro y q
  obtain ⟨i,u⟩ := Function.ne_iff.mp q
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u]),mul_zero]

end Holant.Framework.PortSpan
