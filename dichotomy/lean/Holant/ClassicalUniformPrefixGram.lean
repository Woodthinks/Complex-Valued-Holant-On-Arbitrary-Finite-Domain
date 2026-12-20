import Holant.ClassicalHilbertGram
import Holant.ClassicalCross
import Holant.ClassicalUniformPrefixWindow

/-! Filtering and Gram formation commute with isometric compression
of both sides, with no division by a kernel dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Slot.Hilbert
open scoped Classical Kronecker

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem network_isometric_expand (U : Matrix X A ℂ) (V : Matrix Y B ℂ) (R : Op (A × B)) :
    network (expand (U ⊗ₖ V) R) = paired U U * network R * (paired V V)ᵀ := by
  have single (p q : A × B) (z : ℂ) :
      Matrix.single p q z = Matrix.single p.1 q.1 z ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single,mul_one]
  rw [Matrix.matrix_eq_sum_single R]
  simp only [expand_sum,net_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [single,expand_pair,net_prod,net_prod,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,Matrix.transpose_transpose,
    paired_expand,paired_expand]

omit [DecidableEq X] in
theorem paired_expand_intertwine (U : Matrix X A ℂ) (hu : Uᴴ * U = 1) (K : Op A) :
    paired (expand U K) (expand U K) * paired U U = paired U U * paired K K := by
  rw [paired_mul,paired_mul]
  congr 1 <;> simp [Channel.expand,Matrix.mul_assoc,hu]

omit [DecidableEq X] [DecidableEq Y] in
theorem filtered_isometric_expand (U : Matrix X A ℂ) (V : Matrix Y B ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (R : Op (A × B)) (K : Op A) :
    filtered (expand (U ⊗ₖ V) R) (expand U K) =
      expand (paired U U) (filtered R K) := by
  have transposeIso : (paired V V)ᵀ * ((paired V V)ᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      paired_isometry hv,Matrix.transpose_one]
  have gram : paired U U * network R * (paired U U * network R)ᴴ =
      expand (paired U U) (network R * (network R)ᴴ) := by
    simp only [expand,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold filtered
  rw [network_isometric_expand,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (paired V V)ᵀ,transposeIso,Matrix.one_mul,gram,
    expand_comp,paired_expand_intertwine U hu,expand_comp]

end Holant.Pauli.History

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel History
open scoped Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  [∀ i,DecidableEq (D i)] {f : Config D → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)

omit [(i : I) → DecidableEq (D i)] in
theorem density_left : left W.density = reduced f W.old :=
  reduced_left f W.old (Bundle.one D W.i) W.disjoint W.support

theorem density_inverse_root (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s) :
    powerAt (left_pos (reduced_psd f W.three)) (-(1/2)) =
      expand (K.jointInclusion (j := j)) (root (K.jointDensity (j := j)))⁻¹ := by
  calc
    _ = powerAt (reduced_psd f W.old) (-(1/2)) :=
      History.power_eq _ _ W.density_left _
    _ = _ := K.joint_supported_inverse_root W.outside nontrivial independent

theorem filtered_middle (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s) :
    filtered W.density (powerAt (left_pos (reduced_psd f W.three)) (-(1/2))) =
      expand (paired (K.jointInclusion (j := j)) (K.jointInclusion (j := j)))
        (filtered (W.middleDensity K) (root (K.jointDensity (j := j)))⁻¹) := by
  rw [W.density_inverse_root K nontrivial independent,← W.middle_compressed K]
  exact History.filtered_isometric_expand _ _ K.joint_isometry (by simp) _ _

theorem filtered_middle_support (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s) :
    powerAt (History.positivity W.density
      (powerAt (left_pos (reduced_psd f W.three)) (-(1/2)))) 0 =
      expand (paired (K.jointInclusion (j := j)) (K.jointInclusion (j := j)))
        (powerAt (History.positivity (W.middleDensity K)
          (root (K.jointDensity (j := j)))⁻¹) 0) := by
  exact powerAt_expand _ (History.positivity _ _)
    (paired_isometry K.joint_isometry) (W.filtered_middle K nontrivial independent).symm 0

end Holant.Pauli.Change.PrefixWindow
