import Framework.BranchReach

/-! Successive enlargement by the binary generators reaches the exact space in at most d steps. The proof counts strict increases of dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure Module
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

def layers : ℕ → Submodule ℂ (D → ℂ)
  | 0 => Submodule.span ℂ {x | Seed f x}
  | n+1 => layers n ⊔ Submodule.span ℂ
      {y | ∃ A, Letter f A ∧ ∃ x ∈ layers n, y=A *ᵥ x}

omit [DecidableEq D] in
theorem step (n : ℕ) : layers f n ≤ layers f (n+1) := by
  rw [layers]
  exact le_sup_left

theorem bounded (n : ℕ) : layers f n ≤ reachable f := by
  induction n with
  | zero => rw [layers];exact Submodule.span_le.mpr (fun _ => seeded f)
  | succ n ih =>
    rw [layers]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨A,k,x,u,rfl⟩
    exact invariant f _ k _ (ih u)

theorem stopped (n : ℕ) (t : layers f (n+1) ≤ layers f n) :
    layers f n=reachable f := by
  refine le_antisymm (bounded f n) (least f ?_ ?_)
  · intro x h
    have l : layers f 0 ≤ layers f n := monotone_nat_of_le_succ (step f) n.zero_le
    apply l
    rw [layers]
    exact Submodule.subset_span h
  intro A a x k
  apply t
  rw [layers]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨A,a,x,k,rfl⟩)

theorem reaches : layers f (Fintype.card D)=reachable f := by
  by_contra s
  have g (i : ℕ) (e : i ≤ Fintype.card D) : layers f i < layers f (i+1) := by
    refine lt_of_le_not_ge (step f i) fun k => s ?_
    apply le_antisymm (bounded f _)
    rw [← stopped f i k]
    exact monotone_nat_of_le_succ (step f) e
  have d (i : ℕ) (e : i ≤ Fintype.card D + 1) : i ≤ finrank ℂ (layers f i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (g i (by omega)))
  have h := (d _ le_rfl).trans (Submodule.finrank_le _)
  rw [finrank_pi] at h
  omega

end Holant.Framework.Sliding
