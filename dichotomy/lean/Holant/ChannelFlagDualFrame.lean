import Holant.ChannelFlagPadding
import Holant.ChannelFlagCompleteFrame
import Holant.TorusMirror

/-!
# Extension on opposite incidences

Extend the source frame isometry to a unitary on the whole edge.
The opposite isometry must then be its conjugate, and the same edge
change implements the prescribed basis on both sides.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Pauli.Sites

open Matrix Cook.Directed Change
open scoped Classical

variable {C X W D : Type} [Fintype C] [DecidableEq C] [Fintype X]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A X)}
  [Fintype W] {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Fintype D] [Nonempty D] (N : Sites S I (fun _ => D))

open Gauge Channel


open Conditional

omit [Fintype W] in
theorem dual_column {p : Σ u,I u} (F : N.Core p) (G : N.Core (N.σ p)) (h : G = F.dual)
    (x : D) (i : Fin F.n) (j : Fin G.n) (e : j.val = i.val) :
    G.inc (N.e p x) j = star (F.inc x i) := by
  subst G
  have hj : j = i := Fin.ext e
  subst j
  exact F.dual_entry _ _

theorem inclusion_column (t : N.Sources) (d : D) (i : N.Kept t.val) :
    N.inclusion (N.σ t.val) (N.e t.val d) (N.orientedEquiv t i) = star (N.inclusion t.val d i) :=
  N.dual_column _ _ (N.oriented_dual t) _ _ _ (N.oriented_number t i)

variable (Q : ∀ p, Rot (N.Kept p))

def Paired : Prop :=
  ∀ t : N.Sources, Q (N.σ t.val) = dualFrame (N.orientedEquiv t) (Q t.val)

theorem rotated_column (h : N.Paired Q) (t : N.Sources) (d : D) (i : N.Kept t.val) :
    N.rotated Q (N.σ t.val) (N.e t.val d) (N.orientedEquiv t i) =
      star (N.rotated Q t.val d i) := by
  rw [rotated,rotated,h t,Matrix.mul_apply,Matrix.mul_apply,star_sum,
    ← (N.orientedEquiv t).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [N.inclusion_column,dualFrame,mirror,Matrix.submatrix_apply,Matrix.transpose_apply,
    Matrix.conjTranspose_apply,Equiv.symm_apply_apply,star_mul,mul_comm]

theorem code_column (t : N.Sources) (d : D) (i : N.Kept t.val) :
    N.codeMatrix (N.σ t.val) d (N.orientedEquiv t i) = star (N.codeMatrix t.val d i) := by
  simp [codeMatrix,N.code_oriented]

variable [DecidableEq D]

theorem paired_iso (he : ∀ p, N.e p = Equiv.refl D) (h : N.Paired Q) (t : N.Sources) :
    ∃ U : Rot D, U.val * N.rotated Q t.val = N.codeMatrix t.val ∧
      U.valᴴᵀ * N.rotated Q (N.σ t.val) = N.codeMatrix (N.σ t.val) := by
  obtain ⟨U,hu⟩ := Many.Restart.extend_iso (N.rotated_iso Q t.val) (N.code_iso t.val)
  refine ⟨U,hu,?_⟩
  ext d j
  obtain ⟨i,rfl⟩ := (N.orientedEquiv t).surjective j
  have hv (x : D) := N.rotated_column Q h t x i
  simp only [he,Equiv.refl_apply] at hv
  rw [N.code_column,← hu,Matrix.mul_apply,Matrix.mul_apply,star_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.transpose_apply,Matrix.conjTranspose_apply,hv,star_mul,mul_comm]

end Holant.Pauli.Sites