import Framework.ChainSlides

/-! Move the total power to an arbitrary specified site. Induction uses the remaining capacity of this site, so the bound holds simultaneously at every site. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace Holant.Framework.Sliding
open Structure
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]
variable {n : ℕ}

omit [DecidableEq D] [Fintype D] in
theorem balance (x : Fin n → D) (j : Fin n) (y : D) :
    (∑ i, J.a (Function.update x j y i)) + J.a (x j)=
      (∑ i, J.a (x i)) + J.a y := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun i => J.a (x i)) (Finset.mem_univ j),Function.update_self]
  have t : (∑ i ∈ Finset.univ.erase j, J.a (Function.update x j y i))=
      ∑ i ∈ Finset.univ.erase j, J.a (x i) := by
    exact Finset.sum_congr rfl fun i h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [t]
  omega

theorem budget (f : Tensor D n) (s : Slides (shift J) f) (i : Fin n) (y : Fin n → D)
    (v : f y≠0) : ∑ j, J.a (y j) ≤ J.w (y i) := by
  suffices ∀ k (z : Fin n → D), J.w (z i) - J.a (z i)=k → f z≠0 →
      ∑ j, J.a (z j) ≤ J.w (z i) from this _ y rfl v
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z p u
    by_cases b : (∑ j ∈ Finset.univ.erase i, J.a (z j))=0
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),b,zero_add]
      exact J.bounded _
    obtain ⟨j,hj,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have e := ((Finset.mem_erase.mp hj).1).symm
    obtain ⟨a,g⟩ := move J f s z i j e (by omega) u
    obtain ⟨a₁,a₂,_⟩ := J.step _ a
    have b₁ := (J.before (z j) (by omega)).1
    have l := balance J z j (J.down (z j))
    have m := balance J (Function.update z j (J.down (z j))) i (J.up (z i))
    rw [Function.update_of_ne e] at m
    have q := ih _ ?_ _ rfl g
    · rw [Function.update_self] at q
      omega
    rw [Function.update_self]
    omega

end Holant.Framework.Sliding
