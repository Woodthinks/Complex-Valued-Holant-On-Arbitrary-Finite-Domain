import Framework.SampledConnection

/-! A principal submatrix on actual diagrams attains the connection rank. Its order is the exact observable dimension, including dimension zero. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model
open Module Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D A : Type}
variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] (M : Model r D)

theorem grid_full {n : ℕ} (G : Fin n → Pattern r A)
    (h : ∀ q : M.Q A, ∃ c : Fin n → ℂ, ∑ i, c i • M.state (G i)=q) :
    (M.grid G G).rank=finrank ℂ (M.Q A) := by
  refine Nat.le_antisymm (M.grid_rank _ _) ?_
  rw [Matrix.rank_eq_finrank_span_cols,← LinearMap.finrank_range_of_inj (M.measure_injective G h)]
  apply Submodule.finrank_mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨c,rfl⟩ := h q
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i,rfl⟩

theorem attained (A : Type) [Fintype A] [DecidableEq A] :
    ∃ n, ∃ G : Fin n → Pattern r A, Function.Injective G ∧
      (M.grid G G).rank=n ∧ n=finrank ℂ (M.Q A) ∧ n ≤ Fintype.card D ^ Fintype.card A := by
  obtain ⟨n,le,G,inj,t⟩ := sample (M.state (A := A))
  rw [M.spans] at t
  have h := M.grid_full G (fun q => t q Submodule.mem_top)
  have eq := Nat.le_antisymm le (h ▸ (by simpa using (M.grid G G).rank_le_card_width :
    (M.grid G G).rank ≤ n))
  exact ⟨n,G,inj,h.trans eq.symm,eq,le.trans M.rank⟩

theorem connection_rank (A : Type) [Fintype A] [DecidableEq A] :
    IsGreatest {z : ℕ | ∃ i j, ∃ R : Fin i → Pattern r A, ∃ C : Fin j → Pattern r A,
      (M.grid R C).rank=z} (finrank ℂ (M.Q A)) := by
  obtain ⟨n,G,_,h,w,_⟩ := M.attained A
  refine ⟨⟨n,n,G,G,h.trans w⟩,?_⟩
  rintro _ ⟨i,j,R,C,rfl⟩
  exact M.grid_rank R C

end Holant.Framework.Observed.Model
