import Framework.PairCharge

/-! A single annihilating end kills a branching tensor. Among its remaining ends only core and free are possible. Charge zero forces every end to be core. -/
set_option autoImplicit false
set_option maxHeartbeats 1260000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Structure Sliding Incidence PortSpan
variable {D : Type} [Fintype D] [DecidableEq D]
variable {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)
variable {k : ℕ} (g : Tensor D k) (U : Fin k → Matrix D D ℂ)

theorem killed (s : ∀ i y, slice g i y ∈ W) (i : Fin k) (z : (U i)ᵀ*u.A=0) :
    localize g U=0 := by
  have a : act g i (U i)=0 := by
    funext y
    rw [evaluate,← u.fixed _ (s i y),mulVec_mulVec,z,zero_mulVec]
    rfl
  have b : localize g U=localize (act g i (U i)) (Function.update U i 1) := by
    rw [act,composite]
    congr 1
    funext j
    by_cases h : j=i
    · subst j;simp [atSite]
    simp [h,atSite]
  rw [b,a]
  funext y
  simp [localize]

theorem branch_charge (t : Fin k → Tag) (a : ∀ i, Fits u.A (t i) (U i))
    (s : ∀ i y, slice g i y ∈ W) (h : localize g U≠0) : Viable t := by
  have q (i : Fin k) : ¬(t i=.dark ∨ t i=.radial) :=
    fun z => h (killed u g U s i ((a i).kills z))
  have p (i : Fin k) : 0 ≤ charge (t i) ∧ (charge (t i)=0 → t i=.main) := by
    have := q i
    cases e : t i <;> simp_all [charge]
  refine ⟨Finset.sum_nonneg (fun i _ => (p i).1),?_⟩
  intro l _ i
  apply (p i).2
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (p j).1)).mp l i (Finset.mem_univ _)

end Holant.Framework.Reached
