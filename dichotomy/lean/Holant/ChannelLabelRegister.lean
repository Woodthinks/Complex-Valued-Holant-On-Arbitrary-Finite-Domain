import Holant.ChannelCentral

/-!
# A normalized classical register

Unshuffling the equal-label projector gives a positive matrix on matrix
space. Its orthonormal eigenvectors are the central projections divided by
the square roots of their dimensions. The square root and inverse square
root give the two normalization operations, including unequal dimensions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Interpolation
open scoped Kronecker

namespace Corners.Chart
variable [DecidableEq X] {A : SA X} {D : Op X} {L : Labels} (C : Chart A D L)

def dimension (i : L.Index) := trace (C.central i)
def scale (i : L.Index) : ℂ := Real.sqrt (C.dimension i).re
def tag (i : L.Index) := (C.scale i)⁻¹ • C.central i

theorem dimension_pos (i : L.Index) : 0 < C.dimension i := by
  rw [dimension,(C.central_projection i).trace_eq_rank]
  exact Nat.cast_pos.mpr ((C.central_projection i).rank_pos (C.central_ne i))

theorem scale_pos (i : L.Index) : 0 < C.scale i :=
  Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (Complex.pos_iff.mp (C.dimension_pos i)).1,rfl⟩

theorem scale_sq (i : L.Index) : C.scale i ^ 2 = C.dimension i :=
  sqrt_nonneg_sq (C.dimension_pos i).le

theorem tag_herm (i : L.Index) : (C.tag i)ᴴ = C.tag i := by
  simp [tag,scale,C.central_star]

theorem tag_central (i : L.Index) : C.scale i • C.tag i = C.central i := by
  rw [tag,smul_inv_smul₀ (C.scale_pos i).ne']

theorem tag_mul (i j : L.Index) :
    C.tag i * C.tag j = if i = j then (C.dimension i)⁻¹ • C.central i else 0 := by
  rw [tag,tag,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  split
  · subst j
    rw [(C.central_projection i).idem,← sq,inv_pow,C.scale_sq]
  · rw [C.central_disjoint ‹_›,smul_zero]

theorem tag_trace (i j : L.Index) :
    trace (C.tag i * C.tag j) = if i = j then 1 else 0 := by
  rw [C.tag_mul]
  split
  · rw [Matrix.trace_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (C.dimension_pos i).ne'
  · exact Matrix.trace_zero _ _

def labelFrame : Frame (X × X) L.Index where
  vec i := pack (C.tag i)
  orth i j := by rw [pack_trace,C.tag_herm,C.tag_trace]

def register := unshuffle C.equalLabels

theorem register_formula : C.register = ∑ i, outer (C.central i) := by
  rw [register,equalLabels,unshuffle_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair]
  have he : C.central i ⊗ₖ C.central i = shuffle (outer (C.central i)) := by
    rw [shuffle_outer,C.central_star]
  rw [he, unshuffle_shuffle]

theorem register_diagonal : C.register = C.labelFrame.diagonal C.dimension := by
  rw [C.register_formula, Frame.diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : outer (C.central i) = outer (C.scale i • C.tag i) :=
    congrArg outer (C.tag_central i).symm
  rw [he]
  change outer (C.scale i • C.tag i) = C.dimension i • outer (C.tag i)
  unfold outer
  rw [map_smul, star_smul, show star (C.scale i) = C.scale i from
    IsSelfAdjoint.of_nonneg (C.scale_pos i).le]
  ext p q
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,← C.scale_sq i]
  ring

theorem register_positive : C.register.PosSemidef := by
  rw [C.register_diagonal]
  exact (C.labelFrame.diagonal_nonneg _ fun i => (C.dimension_pos i).le).posSemidef

def labelProjection := C.labelFrame.diagonal 1

theorem labelProjection_support : SupportOf C.register C.labelProjection := by
  rw [C.register_diagonal,labelProjection]
  refine ⟨(C.labelFrame.diagonal_nonneg 1 (fun _ => zero_le_one)).posSemidef.isHermitian.eq,?_,?_⟩
  · rw [Frame.diagonal_product]
    simp only [Pi.one_apply,one_mul]
  · intro B hb
    have he : C.labelFrame.diagonal (fun i => (C.dimension i)⁻¹) *
        C.labelFrame.diagonal C.dimension = C.labelFrame.diagonal 1 := by
      rw [Frame.diagonal_product]
      exact congrArg C.labelFrame.diagonal (funext fun i => inv_mul_cancel₀ (C.dimension_pos i).ne')
    rw [← he,Matrix.mul_assoc,hb,Matrix.mul_zero]

theorem labelProjection_hull :
    pack C.labelProjection ∈ hull (positivePowers C.register) :=
  C.labelProjection_support.mem_hull C.register_positive

theorem register_root : root C.register = C.labelFrame.diagonal C.scale := by
  have he : C.dimension = fun i => C.scale i ^ 2 := funext fun i => (C.scale_sq i).symm
  rw [C.register_diagonal,he,Frame.diagonal_root _ _ (fun i => (C.scale_pos i).le)]

theorem register_root_hull : pack (root C.register) ∈ hull (positivePowers C.register) := by
  rw [← powerAt_root C.register_positive]
  exact powerAt_hull _ _

theorem label_action (w : L.Index → ℂ) (B : Op X) :
    action (C.labelFrame.diagonal w) B = ∑ i, w i • trace (C.tag i * B) • C.tag i := by
  change action (∑ i, w i • outer (C.tag i)) B = _
  simp only [action_sum,action_smul,action_outer,C.tag_herm]

theorem label_eigenvector (w : L.Index → ℂ) (i : L.Index) :
    action (C.labelFrame.diagonal w) (C.tag i) = w i • C.tag i := by
  rw [C.label_action]
  simp [C.tag_trace,ite_smul,smul_ite]

theorem decode (i : L.Index) : action (root C.register) (C.tag i) = C.central i := by
  rw [C.register_root,C.label_eigenvector,C.tag_central]

theorem encode (i : L.Index) :
    action (powerAt C.register_positive (-(1/2))) (C.central i) = C.tag i := by
  have he : action (powerAt C.register_positive (-(1/2)))
      (action (root C.register) (C.tag i)) = C.tag i := by
    rw [← action_mul, ← powerAt_root C.register_positive,powerAt_mul,neg_add_cancel,
      ← C.labelProjection_support.eq_powerAt C.register_positive, labelProjection,
      C.label_eigenvector,Pi.one_apply,one_smul]
  rwa [C.decode] at he

theorem cyclic_copy (i j k : L.Index) :
    trace (C.tag i * C.tag j * action (root C.register) (C.tag k)) =
      if i = j ∧ j = k then 1 else 0 := by
  rw [C.decode,C.tag_mul]
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp only [↓reduceIte,and_self,Matrix.smul_mul,(C.central_projection i).idem,
        Matrix.trace_smul,smul_eq_mul]
      exact inv_mul_cancel₀ (C.dimension_pos i).ne'
    · simp [hik,C.central_disjoint hik]
  · simp [hij]

theorem uniform : action (powerAt C.register_positive (-(1/2))) (1 : Op X) = ∑ i, C.tag i := by
  have he (M : Op (X × X)) : action M 1 = ∑ i, action M (C.central i) := by
    rw [← C.central_total]
    unfold action
    rw [map_sum,Matrix.mulVec_sum,map_sum]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => C.encode i

end Corners.Chart
end Holant.Channel