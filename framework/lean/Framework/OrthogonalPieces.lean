import Framework.ConnectedSum
import Framework.OnePortMaps
import Framework.BundleBridge

/-! Orthogonal embeddings convert the usual synchronous direct-sum hypothesis into the projection identities. Positive arities prevent zero-ary scalar terms from being duplicated. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Structure Bond

variable {I D T : Type} {r : I → ℕ} {L : T → Type} [Fintype T]
variable [Fintype D] [DecidableEq D] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
variable (U : ∀ i, Matrix D (L i) ℂ)

def project (i : T) := U i*(U i)ᵀ

structure Coordinates : Prop where
  frame (i : T) : (U i)ᵀ*U i=1
  perpendicular (i j : T) : i≠j → (U i)ᵀ*U j=0

omit [Fintype T] [DecidableEq D] in
theorem Coordinates.orthogonal (h : Coordinates U) : Orthogonal (project U) where
  symm _ := by rw [project,transpose_mul,transpose_transpose]
  idempotent i := by
    unfold project
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (U i) _ (U i),h.frame,Matrix.mul_one]
  disjoint {i j} t := by
    unfold project
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (U i) _ (U j),h.perpendicular i j t,
      Matrix.mul_zero,Matrix.zero_mul]

variable (f : (i : I) → Tensor D (r i)) (g : (j : T) → (i : I) → Tensor (L j) (r i))
variable (rpos : ∀ i, 0 < r i) (h : Coordinates U)
variable (sum : ∀ i, f i=∑ j, change (g j) (U j)ᵀ i)
include rpos h sum

omit [DecidableEq D] in
theorem extract (j : T) : change f (U j)=g j := by
  classical
  funext i x
  have t : change f (U j) i x=∑ k, change (change (g k) (U k)ᵀ) (U j) i x := by
    unfold change
    rw [sum i]
    simp only [Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [change,Finset.sum_mul]
  rw [t,Fintype.sum_eq_single j,BundledEdges.twice,h.frame]
  · exact congrFun (PortSpan.unchanged (g j i)) x
  intro k m
  rw [BundledEdges.twice,h.perpendicular _ _ m]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0,rpos i⟩ : Fin (r i))) (by rfl),mul_zero]

omit [DecidableEq D] in
theorem resolved : Resolves f (project U) := by
  intro i
  rw [sum i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← extract U f g rpos h sum j,BundledEdges.twice,project]

end Holant.Framework.DirectSum
