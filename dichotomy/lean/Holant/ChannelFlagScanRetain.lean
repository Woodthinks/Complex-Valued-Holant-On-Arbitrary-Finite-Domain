import Holant.ChannelFlagScanScaled
import Holant.ClassicalRetain

/-!
# Spectra of the two marginals with a retained classical register

The right marginal is block diagonal in the register. The left
marginal is a sum weighted by the ranks of the register sectors.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Spectra

open Matrix Finset Holant.Pauli
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
    {L H : Set ℂ} {n : ℕ}

open Conditional Center
variable {B : Type} [Fintype B] [DecidableEq B] {E : I → Channel.Op B}
    {R : I → Channel.Op (X × Y)} {c : ℂ}

omit [DecidableEq X] [DecidableEq B] [DecidableEq Y] [DecidableEq I] [Fintype Y] [Fintype B] in
theorem retained_right : Channel.right (retain E R) =
    Register.control E (fun i => Channel.right (R i)) := by
  ext ⟨b,y⟩ ⟨d,z⟩
  change (∑ x, Register.control E R (b,x,y) (d,x,z)) = _
  simp only [Register.control,Matrix.sum_apply,kronecker_apply,Channel.right,
    Matrix.of_apply,mul_sum]
  exact sum_comm

variable {D : I → Channel.Op Y}

omit [DecidableEq B] [DecidableEq I] [DecidableEq Y] in
theorem control_mul (he : Sectors E) (i : I) (Q : Channel.Op Y) :
    Register.control E D * (E i ⊗ₖ Q) = E i ⊗ₖ (D i * Q) := by
  rw [Register.control,Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,he.idem]
  intro j _ h
  rw [← Matrix.mul_kronecker_mul,he.orth j i h,Matrix.zero_kronecker]

omit [DecidableEq I] in
theorem control_spectrum (he : Sectors E) (hp : ∀ i, (D i).PosSemidef)
    (hs : ∀ i, In L (D i)) : In L (Register.control E D) := by
  choose F w hf using fun i => HasFrame (hp i)
  let Q (u : I × Y) := E u.1 ⊗ₖ (w u.1 u.2 • (F u.1).unit u.2 u.2)
  have hu : ∑ u, Q u = Register.control E D := by
    rw [Fintype.sum_prod_type,Register.control]
    refine sum_congr rfl fun i _ => ?_
    rw [hf,Frame.diagonal]
    ext ⟨p,q⟩ ⟨r,s⟩
    simp only [Q,kronecker_apply,Matrix.sum_apply,mul_sum]
  have hv (u : I × Y) : Register.control E D * Q u = w u.1 u.2 • Q u := by
    dsimp only [Q]
    rw [control_mul he,hf,Matrix.mul_smul,Frame.diagonal_mul,Matrix.kronecker_smul]
  intro z hz hn
  obtain ⟨⟨i,y⟩,e⟩ := spectrum_sum _ _ (fun u => w u.1 u.2) hu hv hz hn
  rw [← e] at hn ⊢
  exact hs i _ (by rw [hf]; exact ReplayOp.frame_spectrum _ _ y) hn

omit [DecidableEq I] [DecidableEq Y] in
theorem retained_left (he : Sectors E) (hb : Fintype.card B ≤ n)
    (hs : ∀ i, In L (Channel.left (R i)))
    (hw : ∃ (F : Frame X X) (w : I → X → ℂ), ∀ i, Channel.left (R i) = F.diagonal (w i)) :
    In (mixtures n L) (Channel.left (retain E R)) := by
  obtain ⟨F,w,hf⟩ := hw
  let d (x : X) := ∑ i, trace (E i) * w i x
  have e : Channel.left (retain E R) = F.diagonal d := by
    rw [left_retain]
    simp only [hf,Frame.diagonal,smul_sum,d,sum_smul,smul_smul]
    exact sum_comm
  rw [e]
  apply in_frame
  intro x
  apply sum_mem _ (he.bound.trans hb)
  intro i
  exact Set.mem_image2_of_mem (trace_rank he hb i) (entries F (by rw [← hf]; exact hs i) x)

end Spectra
end Holant.Channel.Filtration