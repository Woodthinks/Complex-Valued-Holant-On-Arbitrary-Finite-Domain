import Holant.ChannelFlagScanInverse
import Holant.ClassicalReplay

/-!
# Marginal spectra and support tests
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

open Holant.Pauli
open scoped ComplexOrder MatrixOrder
variable {J : Type} [Fintype J]

def weighted (P : J → Op ℂ X) (w : J → ℂ) : Op ℂ X := ∑ j, w j • P j

omit [DecidableEq X] in
theorem weighted_product {P : J → Op ℂ X} (hi : ∀ i, P i * P i = P i)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) : ProductRule (weighted P) := by
  refine ⟨by simp [weighted],fun p q => ⟨?_,fun c t => ?_⟩⟩
  · unfold weighted
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi,smul_smul,mul_comm]
    intro j _ hj
    rw [Matrix.smul_mul,Matrix.mul_smul,ho i j hj.symm,smul_zero,smul_zero]
  simp only [weighted,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,add_smul,sub_smul,
    smul_eq_mul,← smul_smul,sum_add_distrib,sum_sub_distrib,smul_sum,smul_sub]

omit [DecidableEq X] in
theorem frame_rule [DecidableEq J] (F : Frame X J) : ProductRule F.diagonal := by
  exact weighted_product (P := fun i => F.unit i i)
    (fun i => by simp [Frame.unit_mul]) (fun i j h => by simp [Frame.unit_mul,h])

theorem frame_spectrum [DecidableEq J] (F : Frame X J) (p : J → ℂ) (i : J) :
    p i ∈ spectrum ℂ (F.diagonal p) := by
  rw [spectrum.mem_iff]
  intro h
  have he : F.unit i i = 0 := by
    apply h.mul_right_inj.mp
    rw [Algebra.algebraMap_eq_smul_one,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Frame.diagonal_mul,sub_self,Matrix.mul_zero]
  have hz := F.unit_trace i i
  simp [he] at hz

theorem At.support (ha : A.PosSemidef) (hs : Replay.regular (Good v) A)
    (hb : SupportOf A B) (hm : At v G A) : At v G B := by
  let U := ha.isHermitian.eigenvectorUnitary
  let p := fun i => (ha.isHermitian.eigenvalues i : ℂ)
  let F := Frame.columns U
  have he : F.diagonal p = A :=
    (Frame.columns_diagonal U p).trans ha.isHermitian.spectral_theorem.symm
  have hp (i : X) (hi : p i ≠ 0) : Good v (p i) :=
    hs _ (he ▸ frame_spectrum F p i) hi
  have hr := (frame_rule F).project (he.symm ▸ hm : At v G (F.diagonal p)) hp
  rw [hb.eq_powerAt ha,powerAt]
  have hq : mask p = fun i => if ha.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (ha.isHermitian.eigenvalues i ^ (0:ℝ) : ℝ) := by
    funext i
    simp [mask,p]
  rw [← hq,← Frame.columns_diagonal]
  exact hr

theorem At.inverse_left {M : Blocks X Y} (h : At v (G.pair H) M.rho)
    (hs : Replay.regular (Good v) (Channel.left M.rho)) :
    At v G (M.L.diagonal (M.leftWeight)⁻¹) := by
  have ht : At v G (Channel.left M.rho) := h.trace
  rw [M.left_rho] at hs ht
  exact (frame_rule M.L).invert ht fun i => hs _ (frame_spectrum M.L _ i)


end ReplayOp
end Holant.Channel.Filtration