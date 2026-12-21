import Framework.WeylLetters

/-! Exact recognition of the ordinary Weyl directions from the charges
of the paired input tables. Both copies use precisely the same diagram. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Weyl
open Matrix Structure Charge
variable {D : Type} [Field D] [DecidableEq D] [Fintype D] {ψ : AddChar D ℂ}
variable (h : ψ.IsPrimitive) (F : Alphabet D)

theorem diagonal_span :
    (system h).diagonalSpace = LinearMap.range (systemLetters h).diagMap := by
  let S := systemLetters h
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    refine ⟨fun v => ψ (u.2*v.1-v.2*u.1),?_⟩
    change S.U*diagonal _*S.V = sharp ((system h).L u)
    rw [← eigen h u,Matrix.mul_assoc,S.uv,Matrix.mul_one]
  · rw [(system h).diagonal_dimension,← (system h).card]
    exact S.diag_rank

theorem supply (p : (system h).Supplied (bend (F := F))) :
    (systemLetters h).Projectors (Twin.doubled F) := by
  apply Letters.projectors
  rw [← diagonal_span,Twin.ordinary_eq,ordinary,← Set.range_comp]
  exact (system h).supplied_le _ p

def allowed := (systemLetters h).charges (Twin.doubled F)

theorem test (p : (system h).Supplied (bend (F := F))) (s t : D × D) :
    (∃ M ∈ ordinary F, (systemLetters h).coords (sharp M) s t ≠ 0) ↔
      letter mate s - letter mate t ∈ allowed h F := by
  have a := (supply h F p).test s t
  rw [Twin.ordinary_eq] at a
  unfold allowed
  simp only [Set.exists_mem_image] at a
  exact a

theorem recognition (p : (system h).Supplied (bend (F := F))) :
    (∀ M ∈ ordinary F, ∃ (i : D × D) (c : ℂ), M=c • W ψ i.1 i.2) ↔
      ∀ s t : D × D, s ≠ t → letter mate s - letter mate t ∉ allowed h F := by
  have a := (supply h F p).criterion
  rw [Twin.ordinary_eq,← diagonal_span] at a
  simp only [Set.forall_mem_image,(system h).sharp_membership] at a
  exact a

theorem witness (p : (system h).Supplied (bend (F := F))) {s t : D × D} (n : s ≠ t)
    (e : letter mate s - letter mate t ∈ allowed h F) :
    ∃ G : Diagram F Bool, bend G ≠ 0 ∧
      ∀ (a b : D) (c : ℂ), bend G ≠ c • W ψ a b := by
  obtain ⟨M,⟨G,rfl⟩,k⟩ := (test h F p s t).mpr e
  have v : ∀ (a b : D) (c : ℂ), bend G ≠ c • W ψ a b := by
    intro a b c u
    have m := ((system h).sharp_membership (bend G)).mpr ⟨(a,b),c,u⟩
    rw [diagonal_span] at m
    exact k (((systemLetters h).range_iff _).mp m _ _ n)
  exact ⟨G,fun b => v 0 0 0 (by rw [b,zero_smul]),v⟩

end Holant.Framework.Weyl
