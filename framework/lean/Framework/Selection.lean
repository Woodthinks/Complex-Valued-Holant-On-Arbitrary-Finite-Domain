import Framework.Modes

/-! Extraction of a set of modes from a sequence of vectors known to lie
in a subspace. Apply the shift on the quotient, not on the original vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.Difference
open Module
variable {I V : Type} [AddCommGroup V] [Module ℂ V]

def part (T : End ℂ V) (H : Set ℂ) := ⨆ a ∈ H, T.maxGenEigenspace a

theorem part_disjoint (T : End ℂ V) (H : Set ℂ) :
    Disjoint (part T H) (part T Hᶜ) :=
  T.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right

theorem part_mem {T : End ℂ V} {H : Set ℂ} {a : ℂ} {v : V}
    (ha : a ∈ H) (hv : v ∈ T.maxGenEigenspace a) : v ∈ part T H :=
  (show T.maxGenEigenspace a ≤ part T H by unfold part; exact le_iSup₂ (f := fun b (_ : b ∈ H) => T.maxGenEigenspace b) a ha) hv

theorem complement [FiniteDimensional ℂ V] (T : End ℂ V) (H : Set ℂ) :
    IsCompl (part T H) (part T Hᶜ) := by
  refine ⟨part_disjoint T H,codisjoint_iff.mpr ?_⟩
  unfold part
  rw [← iSup_union,Set.union_compl_self]
  simpa using T.iSup_maxGenEigenspace_eq_top

theorem select [Fintype I] (S : Submodule ℂ V) (w : I → ℕ → V) (u : I → ℂ)
    (H : Set ℂ) [DecidablePred (· ∈ H)] {k : ℕ}
    (kill : ∀ i, (step (u i) ^ k) (w i) = 0)
    (mem : ∀ n, ∑ i, w i n ∈ S) (n : ℕ) :
    (∑ i, if u i ∈ H then w i n else 0) ∈ S := by
  classical
  let A : End ℂ (ℕ → V ⧸ S) := shift
  let v := fun i => S.mkQ ∘ w i
  have inE (i : I) : v i ∈ A.maxGenEigenspace (u i) := by
    apply (End.mem_maxGenEigenspace _ _ _).mpr
    refine ⟨k,?_⟩
    change (step (u i)^k) (S.mkQ ∘ w i) = 0
    rw [← map_step,kill i]
    ext j
    exact map_zero S.mkQ
  have zero : ∑ i, v i = 0 := by
    funext j
    simp only [v,Finset.sum_apply,Function.comp_apply,← map_sum,Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (mem j)
  let p (i : I) := u i ∈ H
  have left : (∑ i with p i, v i) ∈ part A H :=
    Submodule.sum_mem _ fun i hi => part_mem (Finset.mem_filter.mp hi).2 (inE i)
  have right : (∑ i with ¬ p i, v i) ∈ part A Hᶜ :=
    Submodule.sum_mem _ fun i hi => part_mem (Finset.mem_filter.mp hi).2 (inE i)
  have eq : ∑ i with p i, v i = -(∑ i with ¬p i, v i) :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_filter_add_sum_filter_not _ _ _).trans zero)
  have val := Submodule.disjoint_def.mp (part_disjoint A H) _ left
    (by rw [eq]; exact (part A Hᶜ).neg_mem right)
  rw [← Finset.sum_filter]
  apply (Submodule.Quotient.mk_eq_zero S).mp
  rw [← Submodule.mkQ_apply,map_sum]
  simpa only [Finset.sum_apply,v,Function.comp_apply,Pi.zero_apply,p] using congrFun val n

end Holant.Framework.Difference
