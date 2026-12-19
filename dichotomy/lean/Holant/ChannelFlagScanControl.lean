import Holant.ChannelFlagScanSwap
import Holant.ChannelFlagScanGram

/-!
# Equality of matched sector labels

The square of the measured swap is diagonal in the classical sectors.
Interpolation on its nonzero spectrum supplies exact equality, without
first lifting a choice of internal basis.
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

open Holant.Pauli.MatchedSpace Holant.Pauli.Center
variable (M : Blocks X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem measured_square :
    measured M * measured M = weighted (paired M) (fun i => Replay.mass M i ^ 2) := by
  rw [measured,weighted,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,partial_square,smul_smul,pow_two]
  exact fun j _ hj => by
    rw [Matrix.smul_mul,Matrix.mul_smul,partial_cross M i j hj.symm,smul_zero,smul_zero]

theorem control_at (h : At v (G.pair H) M.rho)
    (hs : Replay.cut (Good v) M) : At v (G.pair G) (∑ i, paired M i) := by
  have e := measured_at M h hs
  have hm := e.mul e
  rw [measured_square] at hm
  have hp (i) : Good v (Replay.mass M i ^ 2) := by
    rw [pow_two]; exact (hs.2 i).mul (hs.2 i)
  have hu := (weighted_product (paired_idem M) (paired_orth M)).project hm (fun i _ => hp i)
  have he (i) : mask (fun j => Replay.mass M j ^ 2) i = 1 := ite_eq_right (hp i).ne
  simpa only [weighted,he,one_smul] using hu

theorem partial_at (h : At v (G.pair H) M.rho)
    (hs : Replay.cut (Good v) M) (i : Fin M.n) (hi : At v G (block M i)) :
    At v (G.pair G) (partialSwap M i) := by
  have hm := (hi.pair hi).mul (measured_at M h hs)
  change At v _ (paired M i * measured M) at hm
  rw [measured,Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i)] at hm
  · rw [Matrix.mul_smul,paired_partial,ite_eq_left rfl] at hm
    have ht := hm.smul (hs.2 i).inv
    rwa [smul_smul,inv_mul_cancel₀ (hs.2 i).ne,one_smul] at ht
  intro j _ hj
  rw [Matrix.mul_smul,paired_partial,ite_eq_right (Ne.symm hj),smul_zero]


end ReplayOp
end Holant.Channel.Filtration