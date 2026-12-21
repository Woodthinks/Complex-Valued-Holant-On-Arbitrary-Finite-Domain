import Framework.CycleAssignments

/-! Both directions of cyclic copying. The formula for prime fields specializes the construction with any nontrivial finite additive offset group to the cyclic group of order p. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic
open Plans Structure

variable {S P I V A X : Type} {r : I → ℕ} (l : V → I) (f : (i : I) → Tensor S (r i))
variable [Fintype S] [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [AddGroup P]

theorem forward (w : A × P ≃ Slots r l × P) :
    EO l f w=0 ∨ ∃ (n : ℕ) (u : Slots r l → Fin n),
      n ≤ Fintype.card (Slots r l) ∧ EO l f w=CSP l f u := by
  classical
  by_cases h : Offsets l w
  · let _ := Fintype.ofFinite (Variable l w)
    let e := Fintype.equivFin (Variable l w)
    refine Or.inr ⟨_,e ∘ variableOf l w,size l w,?_⟩
    rw [quotient l f w h]
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl S))
    intro z
    apply congrArg (data l f)
    funext i
    simp
  exact Or.inl (conflict l f w h)

variable [Fintype X] [DecidableEq X]
theorem backward (P : Type) [AddGroup P] [Fintype P] [DecidableEq P] [Nontrivial P]
    (u : Slots r l → X) :
    CSP l f u=(Fintype.card S : ℂ)^Nat.card (Unused u) * EO l f (pairing l u P) := by
  rw [reduction]
  exact factor u (data l f)

theorem cyclic (p : ℕ) [NeZero p] (h : 2 ≤ p) (u : Slots r l → X) :
    CSP l f u=(Fintype.card S : ℂ)^Nat.card (Unused u) * EO l f (pairing l u (ZMod p)) := by
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  exact backward l f _ u

end Holant.Framework.Cyclic
