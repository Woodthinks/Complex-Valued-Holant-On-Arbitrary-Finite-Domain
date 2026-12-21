import Framework.Basis

/-! Sparse cap coordinates and the rank of a weighted partial permutation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework
open Matrix
variable {K I J D : Type} [Field K] [Fintype I] [Fintype J]

def Thin (M : Matrix I J K) : Prop :=
  ∀ i j k, M i j ≠ 0 → M i k ≠ 0 → j=k

/-- Disjoint column supports make exactly the used columns independent. -/
theorem Thin.rank (M : Matrix I J K) (h : Thin M) :
    M.rank = Nat.card {j : J // ∃ i, M i j ≠ 0} := by
  classical
  let S := {j : J // ∃ i, M i j ≠ 0}
  let v (j : S) := M.col j.val
  have span : Submodule.span K (Set.range M.col) = Submodule.span K (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.range_comp_subset_range Subtype.val M.col))
    rintro _ ⟨j,rfl⟩
    by_cases he : ∃ i, M i j ≠ 0
    · exact Submodule.subset_span ⟨⟨j,he⟩,rfl⟩
    · push Not at he
      rw [show M.col j = 0 from funext he]
      exact Submodule.zero_mem _
  have li : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    obtain ⟨i,hi⟩ := j.property
    have hz := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, v, col_apply, smul_eq_mul, Pi.zero_apply] at hz
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_] at hz
    · exact (mul_eq_zero.mp hz).resolve_right hi
    · intro k _ hk
      have e : M i k.val = 0 := by
        by_contra hn
        exact hk (Subtype.ext (h i _ _ hn hi))
      rw [e,mul_zero]
  rw [Matrix.rank_eq_finrank_span_cols,span,finrank_span_eq_card li,Nat.card_eq_fintype_card]

theorem partial_permutation (M : Matrix I J K) (h : Thin M) (g : Thin Mᵀ) :
    M.rank = Nat.card {p : I × J // M p.1 p.2 ≠ 0} := by
  let F : {p : I × J // M p.1 p.2 ≠ 0} → {j : J // ∃ i, M i j ≠ 0} :=
    fun p => ⟨p.val.2,p.val.1,p.property⟩
  rw [Thin.rank M h]
  symm
  apply Nat.card_congr (Equiv.ofBijective F ?_)
  constructor
  · rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ e
    have hj : j=l := congrArg Subtype.val e
    subst l
    have hi := g j i k hij hkl
    subst k
    rfl
  · rintro ⟨j,i,hij⟩
    exact ⟨⟨(i,j),hij⟩,rfl⟩

namespace CapBasis
variable [Fintype D] [DecidableEq J] [Nonempty J] (B : CapBasis K D J)

def residual (M : Matrix I J K) (i : I) := ∑ j, M i j • B.L j

omit [Fintype I] in
/-- A row describes the binary left after the other pairs have been capped.
This works for a flattening with arbitrarily many remaining pairs. -/
theorem thin_iff (M : Matrix I J K) :
    Thin M ↔ ∀ i, ∃ (j : J) (a : K), B.residual M i = a • B.L j := by
  simp only [Thin,B.on_line,residual,B.extract]

theorem rank_readout (M : Matrix I J K)
    (h : ∀ i, ∃ (j : J) (a : K), B.residual M i = a • B.L j) :
    M.rank = Nat.card {j : J // ∃ i, M i j ≠ 0} :=
  Thin.rank _ ((B.thin_iff M).mpr h)

end CapBasis
end Holant.Framework
