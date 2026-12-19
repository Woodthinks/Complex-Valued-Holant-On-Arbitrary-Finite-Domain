import Holant.ClassicalHistory
import Holant.ChannelFlagScanControl

/-!
# Recovering a center on a conditional branch

A normalized two-copy contraction evaluates to a positive weighted
sum of partial exchanges. Its square has exactly the sectors of the
matched decomposition as support, on both original ambient wires.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Conditional

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [Fintype Y] [Fintype Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {h : History S} {M N : Op X} {R : Op Y}

open Filtration.ReplayOp MatchedSpace Mixing

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq Y] in
theorem clasp_eq (A : Op (X × Y)) (B : Op (Z × Y)) :
    clasp A B = left (firstThird Z A * lastTwo X B) := by
  ext ⟨x,z⟩ ⟨u,w⟩
  simp [clasp,left,firstThird,lastTwo,across,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq X] [DecidableEq Y] in
theorem left_weight (W : Blocks X Y) (u : W.AB) : 0 < W.leftWeight u := by
  have h {I : Type} [Fintype I] (p : Amplitudes I) (i : I) : 0 < p.mass i :=
    pow_pos (Complex.zero_lt_real.mpr (p.positive i)) _
  exact mul_pos (mul_pos (h _ _) (h _ _)) (h _ _)

omit [DecidableEq X] [DecidableEq Y] in
theorem mass_positive (W : Blocks X Y) (i : Fin W.n) : 0 < Replay.mass W i := by
  have : Nonempty (W.C i) := amplitude_nonempty (W.theta i)
  exact Finset.sum_pos (fun c _ => pow_pos
    (pow_pos (Complex.zero_lt_real.mpr ((W.theta i).positive c)) 2) 2) Finset.univ_nonempty

omit [DecidableEq X] [DecidableEq Y] in
theorem paired_sectors (W : Blocks X Y) : Sectors (paired W) where
  adj i := by rw [Filtration.ReplayOp.paired,Matrix.conjTranspose_kronecker,(Center.sector_list W).adj]
  idem := paired_idem W
  orth := paired_orth W
  live i := Register.kronecker_ne (block_live W i) (block_live W i)

variable [DecidableEq D] [Nonempty D]

theorem Has.clasp {A : Op (X × Y)} {B : Op (Z × Y)} (ha : h.Has (P.pair Q) A)
    (H : Physical S) (hb : h.Has (T.pair Q) B) :
    h.Has (P.pair T) (Filtration.ReplayOp.clasp A B) := by
  rw [clasp_eq]
  exact (((ha.pair H (h.one H T)).move (Slot.Spread.move_across P T Q)).mul
    (((h.one H P).pair H hb).move (assoc P T Q))).left

theorem Has.copy (W : Blocks X Y) (hg : h.Has (P.pair Q) W.rho) (H : Physical S) :
    h.Has (P.pair P) (Register.control (block W) (block W)) := by
  have hx := hg.left
  rw [W.left_rho] at hx
  have hv : h.Has P (W.L.diagonal (W.leftWeight)⁻¹) := by
    change h.Has P (Display.diag (fun u : W.AB => W.L.unit u u) fun i => (W.leftWeight i)⁻¹)
    rw [← Display.diag_inv (Center.atoms W) (left_weight W)]
    exact hx.power H _ _
  have hn : h.Has (P.pair Q) (normalized W) := (hv.pair H (h.one H Q)).mul hg
  have hs := hn.clasp H hn
  rw [clasp_normalized] at hs
  have ht := hs.mul hs
  rw [measured_square] at ht
  have hp (i : Fin W.n) := pow_pos (mass_positive W i) 2
  rw [show Register.control (block W) (block W) = Display.diag (paired W) (fun _ => 1) by
    rw [Display.diag_one]; rfl,← Display.diag_zero (paired_sectors W) hp]
  exact ht.power H _ _

end History

end Holant.Pauli

