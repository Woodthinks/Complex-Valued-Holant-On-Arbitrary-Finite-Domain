import Framework.JordanSteps
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! An arbitrary lift of a basis of the range, together with a basis of the kernel, is a basis. Empty index sets are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.Sliding
open Module
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable {D K : Type}

theorem extend {v : D → M} (h : LinearIndependent ℂ v) :
    ∃ (U : Type) (b : Basis (D ⊕ U) ℂ M), ∀ i, b (Sum.inl i)=v i := by
  classical
  refine ⟨_,Basis.sumExtend h,?_⟩
  intro i
  unfold Basis.sumExtend
  rw [Basis.reindex_apply,Basis.extend_apply_self]
  rfl

variable [Fintype D] [Fintype K] (T : Module.End ℂ M)
variable (b : Basis D ℂ T.range) (c : Basis K ℂ T.ker) (v : D → M)
variable (p : ∀ i, T (v i)=b i)
include b p

theorem independent :
    LinearIndependent ℂ (Sum.elim v (fun i => (c i).val)) := by
  have e := b.linearIndependent.map' T.range.subtype (Submodule.ker_subtype _)
  have l := c.linearIndependent.map' T.ker.subtype (Submodule.ker_subtype _)
  rw [Fintype.linearIndependent_iff] at e l ⊢
  intro a h
  rw [Fintype.sum_sum_type] at h
  have k : ∀ i, T (c i)=0 := fun i => (c i).property
  have s := congrArg T h
  simp only [map_add,map_sum,map_smul,Sum.elim_inl,Sum.elim_inr,p,k,smul_zero,Finset.sum_const_zero,
    add_zero,map_zero] at s
  have f : ∀ i, a (Sum.inl i)=0 := e _ s
  simp only [f,zero_smul,Finset.sum_const_zero,zero_add,Sum.elim_inr] at h
  exact fun x => Sum.rec f (l (fun i => a (Sum.inr i)) h) x

theorem lift_basis [FiniteDimensional ℂ M] :
    ∃ d : Basis (D ⊕ K) ℂ M, (∀ i, d (Sum.inl i)=v i) ∧
      (∀ i, d (Sum.inr i)=c i) := by
  have k : Fintype.card (D ⊕ K)=finrank ℂ M := by
    rw [Fintype.card_sum,← finrank_eq_card_basis b,← finrank_eq_card_basis c,
      T.finrank_range_add_finrank_ker]
  have h := independent T b c v p
  exact ⟨Basis.mk h (h.span_eq_top_of_card_eq_finrank' k).ge,
    fun _ => by rw [Basis.mk_apply];rfl,fun _ => by rw [Basis.mk_apply];rfl⟩

end Holant.Framework.Sliding
