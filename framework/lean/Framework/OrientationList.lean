import Framework.OrientationSupport

/-! A connected input with complementary local sign lists needs at most two oriented evaluations. Any supplied superset of surviving orientations is also a correct list. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure Realification

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))
variable (X Y : Matrix D L ℂ)

omit [Fintype V] [Fintype L] in
theorem shortlist (c : Connected G) (h : Alternatives f X Y) :
    ∃ s : Finset (E → Bool), s.card ≤ 2 ∧ ∀ i, Live G f X Y i → i ∈ s := by
  by_cases a : ∃ i, Live G f X Y i
  · obtain ⟨i,hi⟩ := a
    refine ⟨{i,opposite i},Finset.card_le_two,fun j v => ?_⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using compare G f X Y c h hi v
  exact ⟨∅,by simp,fun i k => (a ⟨i,k⟩).elim⟩

variable [DecidableEq D] {M : Matrix D D ℂ}

theorem subset (p : M*M=M) (u : M*Mᵀ=0) (v : Mᵀ*M=0)
    (n : 2*M.rank=Fintype.card D) (h : X*Yᵀ=M)
    {s : Finset (E → Bool)} (l : ∀ i, Live G f X Y i → i ∈ s) :
    G.eval f Empty.elim=∑ i ∈ s, piece G f X Y i := by
  rw [orientation G f p u v n h]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ k =>
    inactive G f X Y (fun a => k (l i a)))).symm

theorem two (p : M*M=M) (u : M*Mᵀ=0) (v : Mᵀ*M=0)
    (n : 2*M.rank=Fintype.card D) (h : X*Yᵀ=M)
    (c : Connected G) (a : Alternatives f X Y) :
    ∃ s : Finset (E → Bool), s.card ≤ 2 ∧
      G.eval f Empty.elim=∑ i ∈ s, piece G f X Y i := by
  obtain ⟨s,m,b⟩ := shortlist G f X Y c a
  exact ⟨s,m,subset G f X Y p u v n h b⟩

end Holant.Framework.Incidence
