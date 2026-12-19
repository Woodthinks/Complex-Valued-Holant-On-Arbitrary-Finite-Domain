import Holant.SharedLog

/-! Reindexing and duality for the supported logarithm. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Frame

theorem bar_diagonal [DecidableEq I] [Fintype I] (F : Frame X I) (a : I → ℂ) :
    F.bar.diagonal a = (F.diagonal a)ᵀ := by
  ext x y
  simp only [diagonal,bar_unit,Matrix.sum_apply,Matrix.smul_apply,Matrix.transpose_apply]

def reindex (e : X ≃ Y) [DecidableEq I] (F : Frame Y I) : Frame X I where
  vec i x := F.vec i (e x)
  orth i j := (e.sum_comp (fun y => star (F.vec i y) * F.vec j y)).trans (F.orth i j)

theorem reindex_diagonal (e : X ≃ Y) [DecidableEq I] [Fintype I] (F : Frame Y I)
    (a : I → ℂ) : (F.reindex e).diagonal a = (F.diagonal a).submatrix e e := by
  ext x y
  simp only [diagonal,reindex,Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply,unit_apply]

end Frame

variable [DecidableEq X] [DecidableEq Y]

theorem log_dual {M : Op X} (h : M.PosSemidef) :
    supportedLog Mᵀ = (supportedLog M)ᵀ := by
  let F := Frame.columns h.isHermitian.eigenvectorUnitary
  let a := fun i => (h.isHermitian.eigenvalues i : ℂ)
  have e : F.diagonal a = M := (Frame.columns_diagonal _ _).trans h.isHermitian.spectral_theorem.symm
  rw [log_frame h _ _ e.symm,log_frame h.transpose F.bar a (by rw [F.bar_diagonal,e]),
    F.bar_diagonal]

theorem log_reindex {M : Op Y} (h : M.PosSemidef) (e : X ≃ Y) :
    supportedLog (M.submatrix e e) = (supportedLog M).submatrix e e := by
  let F := Frame.columns h.isHermitian.eigenvectorUnitary
  let a := fun i => (h.isHermitian.eigenvalues i : ℂ)
  have ha : F.diagonal a = M := (Frame.columns_diagonal _ _).trans h.isHermitian.spectral_theorem.symm
  rw [log_frame h _ _ ha.symm,log_frame (h.submatrix e) (F.reindex e) a
    (by rw [F.reindex_diagonal,ha]),F.reindex_diagonal]

theorem log_commute {M : Op X} (h : M.PosSemidef) {N : Op X} (e : Commute M N) :
    Commute (supportedLog M) N := log_intertwine h h N e

end Holant.Channel
