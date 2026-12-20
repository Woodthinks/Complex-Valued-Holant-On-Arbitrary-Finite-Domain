import Holant.ClassicalUniformPrefixCases
import Holant.ChannelCompression
import Holant.ChannelPowers
import Holant.ClassicalRanks

/-! Every fixed prefix has its own intrinsic full-support coordinate
space.  Its inclusion and inverse root are the spectral support and
supported inverse root of the original physical marginal. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel MatchedSpace
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f) (s : Finset I)

/-- Spectral coordinates include precisely the nonzero eigenspaces of
the prefix marginal, including when the ambient marginal is singular. -/
structure PrefixSupport (h : Ready f) (t : Finset I) where
  dim : ℕ
  positiveDim : 0 < dim
  frame : Frame (Slice D t) (Fin dim)
  weights : Amplitudes (Fin dim)
  diagonal : frame.diagonal weights.mass = reduced f (Bundle.view D t)

theorem prefixSupport_exists : Nonempty (Change.PrefixSupport ready s) := by
  let A := Bundle.view D s
  obtain ⟨n,F,p,hp⟩ := Frame.spectral_frame (reduced_psd f A)
    (reduced_trace f A ready.normalized)
  have rank : (reduced f A).rank = n := by
    rw [← hp,frame_rank F _ (mass_ne p),Fintype.card_fin]
  exact ⟨⟨n,rank ▸ reduced_positive f A ready.normalized,F,p,hp⟩⟩

namespace PrefixSupport

variable {ready s} (K : Change.PrefixSupport ready s)

def inclusion : Matrix (Slice D s) (Fin K.dim) ℂ := K.frame.columnsMatrix

def density : Op (Fin K.dim) := Matrix.diagonal K.weights.mass

theorem isometry : K.inclusionᴴ * K.inclusion = 1 := K.frame.isometry

theorem density_positive : K.density.PosDef := by
  rw [density,← K.frame.compression]
  exact frame_positive K.frame K.weights

theorem expand_density : expand K.inclusion K.density = reduced f (Bundle.view D s) :=
  (K.frame.matrix_diagonal _).trans K.diagonal

theorem rank : (reduced f (Bundle.view D s)).rank = K.dim := by
  rw [← K.diagonal,frame_rank K.frame _ (mass_ne K.weights),Fintype.card_fin]

/-- Physical support projection of the prefix marginal. -/
theorem support : powerAt (reduced_psd f (Bundle.view D s)) 0 =
    K.inclusion * K.inclusionᴴ := by
  rw [powerAt_expand _ K.density_positive.posSemidef K.isometry K.expand_density,
    powerAt_zero K.density_positive,Channel.expand,Matrix.mul_one]

/-- The supported physical inverse root acts as the ordinary inverse
root on the intrinsic prefix, and vanishes off its support. -/
theorem supported_inverse_root :
    powerAt (reduced_psd f (Bundle.view D s)) (-(1/2)) =
      expand K.inclusion (root K.density)⁻¹ := by
  rw [powerAt_expand _ K.density_positive.posSemidef K.isometry K.expand_density,
    powerAt_inv_root K.density_positive]

theorem support_fixes_marginal :
    (K.inclusion * K.inclusionᴴ) * reduced f (Bundle.view D s) =
      reduced f (Bundle.view D s) := by
  rw [← K.diagonal]
  exact K.frame.projection_fixes _

section Independent

variable [∀ i,DecidableEq (D i)] {j : I} (outside : j ∉ s)

def jointInclusion : Matrix (D j × Slice D s) (D j × Fin K.dim) ℂ :=
  (1 : Op (D j)) ⊗ₖ K.inclusion

def jointDensity : Op (D j × Fin K.dim) :=
  reduced f (Bundle.one D j) ⊗ₖ K.density

theorem joint_isometry : (K.jointInclusion (j := j))ᴴ * K.jointInclusion (j := j) = 1 := by
  rw [jointInclusion,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,K.isometry,Matrix.one_kronecker_one]

omit [∀ i,DecidableEq (D i)] in
theorem joint_density_positive : (K.jointDensity (j := j)).PosDef :=
  (ready.full j).kronecker K.density_positive

/-- On an independent prefix the entire old joint marginal has full
support in the tensor product of the actual single position and the
intrinsic support of the prefix. -/
theorem joint_expand (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j s) :
    expand (K.jointInclusion (j := j)) (K.jointDensity (j := j)) =
      reduced f ((Bundle.view D s).add j outside) := by
  rw [ready.product (Bundle.view D s) outside nontrivial independent]
  rw [jointInclusion,jointDensity,Channel.expand,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul,Matrix.mul_one]
  exact congrArg (fun x => reduced f (Bundle.one D j) ⊗ₖ x) K.expand_density

theorem joint_support (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j s) :
    powerAt (reduced_psd f ((Bundle.view D s).add j outside)) 0 =
      K.jointInclusion (j := j) * (K.jointInclusion (j := j))ᴴ := by
  rw [powerAt_expand _ K.joint_density_positive.posSemidef K.joint_isometry
    (K.joint_expand outside nontrivial independent),
    powerAt_zero K.joint_density_positive,Channel.expand,Matrix.mul_one]

theorem joint_supported_inverse_root (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j s) :
    powerAt (reduced_psd f ((Bundle.view D s).add j outside)) (-(1/2)) =
      expand (K.jointInclusion (j := j)) (root (K.jointDensity (j := j)))⁻¹ := by
  rw [powerAt_expand _ K.joint_density_positive.posSemidef K.joint_isometry
    (K.joint_expand outside nontrivial independent),powerAt_inv_root K.joint_density_positive]

end Independent

end PrefixSupport
end Holant.Pauli.Change
