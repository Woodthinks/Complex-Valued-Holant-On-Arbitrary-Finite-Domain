import Holant.MachineCut
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Completeness of a maximal projector family

The number of nonzero, mutually orthogonal idempotents determines
completeness independently of the ground characteristic.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Cut
open Matrix

variable {I X K : Type} [Fintype I] [Fintype X] [DecidableEq X] [Field K]
  {P : I → Matrix X X K}

theorem complete (h : Cut P) (size : Fintype.card I = Fintype.card X) :
    ∑ i, P i = 1 := by
  classical
  have c (i) : ∃ v, P i *ᵥ v ≠ 0 := by
    by_contra! z
    exact h.live i (Matrix.mulVec_injective (funext fun a => by rw [z,Matrix.zero_mulVec]))
  choose v hv using c
  let f := fun i => P i *ᵥ v i
  have same (i) : P i *ᵥ f i = f i := by
    unfold f
    rw [Matrix.mulVec_mulVec,h.idem]
  have other (i j) (e : i ≠ j) : P i *ᵥ f j = 0 := by
    unfold f
    rw [Matrix.mulVec_mulVec,h.orth i j e,Matrix.zero_mulVec]
  have line : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have t := congrArg (P i *ᵥ ·) hg
    rw [Matrix.mulVec_sum,Matrix.mulVec_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Matrix.mulVec_smul,same] at t
    · exact (smul_eq_zero.mp t).resolve_right (hv i)
    intro j _ hj
    rw [Matrix.mulVec_smul,other i j (Ne.symm hj),smul_zero]
  have span := line.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_pi,size])
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.one_mulVec]
  have hx : x ∈ Submodule.span K (Set.range f) := by rw [span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    rw [Matrix.sum_mulVec,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),same]
    exact fun j _ hj => other j i hj
  | zero => exact Matrix.mulVec_zero _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add,hx,hy]
  | smul a x _ hx => rw [Matrix.mulVec_smul,hx]

end Holant.Oracle.Chart.Cut
