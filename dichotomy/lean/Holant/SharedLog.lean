import Holant.SharedSubstitute

/-! The logarithm on the image, zero on the kernel. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

open Gauge Corners Mixing Interpolation
variable [DecidableEq X] [DecidableEq Y]

def logarithm (z : ℂ) : ℂ := Real.log ‖z‖

theorem logarithm_zero : logarithm 0 = 0 := by simp [logarithm]

theorem logarithm_real (r : ℝ) (hr : 0 ≤ r) : logarithm r = Real.log r := by
  simp [logarithm,abs_of_nonneg hr]

theorem logarithm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logarithm (a*b) = logarithm a + logarithm b := by
  simp [logarithm,Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]

def supportedLog (R : Op X) : Op X :=
  if h : R.IsHermitian then realRotate h.eigenvectorUnitary (Real.log ∘ h.eigenvalues)
  else 0

theorem log_real {R : Op X} (h : R.IsHermitian) :
    supportedLog R = realRotate h.eigenvectorUnitary (Real.log ∘ h.eigenvalues) := by
  simp [supportedLog,h]

theorem log_hermitian {R : Op X} (h : R.IsHermitian) : (supportedLog R).IsHermitian := by
  rw [log_real h]
  exact realRotate_hermitian _ _

theorem log_tangent_of_pos {R : Op X} (h : R.PosDef) {S : Set (Op X)}
    (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (hr : R ∈ S) :
    supportedLog R ∈ tangent S := by
  rw [log_real h.isHermitian]
  refine log_tangent h1 hm h.eigenvalues_pos ?_
  have e : realRotate h.isHermitian.eigenvectorUnitary h.isHermitian.eigenvalues = R :=
    h.isHermitian.spectral_theorem.symm
  rw [e]
  exact subset_cone _ ⟨_,hr,rfl⟩

theorem log_frame {R : Op X} (h : R.PosSemidef) [Fintype I] [DecidableEq I]
    (F : Frame X I) (a : I → ℂ) (e : R = F.diagonal a) :
    supportedLog R = F.diagonal (logarithm ∘ a) := by
  let U := h.isHermitian.eigenvectorUnitary
  let b : X → ℂ := fun i => h.isHermitian.eigenvalues i
  have hf : (Frame.columns U).diagonal 1 = 1 :=
    (Frame.columns_diagonal U _).trans (rotateDiagonal_one U)
  have ha : (Frame.columns U).diagonal b = R :=
    (Frame.columns_diagonal U _).trans h.isHermitian.spectral_theorem.symm
  have hx : logarithm ∘ b = fun i => ((Real.log (h.isHermitian.eigenvalues i) : ℝ) : ℂ) :=
    funext fun i => logarithm_real _ (h.eigenvalues_nonneg i)
  have he := (Frame.columns U).transform F b a (1 : Op X) hf
    (by rw [ha,e,Matrix.mul_one,Matrix.one_mul]) logarithm logarithm_zero
  rw [Matrix.mul_one,Matrix.one_mul,hx,Frame.columns_diagonal] at he
  exact (log_real h.isHermitian).trans he

theorem log_intertwine {R : Op X} {S : Op Y} (h : R.PosSemidef) (g : S.PosSemidef)
    (T : Matrix X Y ℂ) (e : R * T = T * S) :
    supportedLog R * T = T * supportedLog S := by
  let U := h.isHermitian.eigenvectorUnitary
  let V := g.isHermitian.eigenvectorUnitary
  let a : X → ℂ := fun i => h.isHermitian.eigenvalues i
  let b : Y → ℂ := fun i => g.isHermitian.eigenvalues i
  have ha : (Frame.columns U).diagonal a = R :=
    (Frame.columns_diagonal U _).trans h.isHermitian.spectral_theorem.symm
  have hb : (Frame.columns V).diagonal b = S :=
    (Frame.columns_diagonal V _).trans g.isHermitian.spectral_theorem.symm
  rw [log_frame h _ _ ha.symm,log_frame g _ _ hb.symm]
  exact (Frame.columns U).transform _ a b T
    ((Frame.columns_diagonal U _).trans (rotateDiagonal_one U)) (by rw [ha,hb,e])
    logarithm logarithm_zero

end Holant.Channel
