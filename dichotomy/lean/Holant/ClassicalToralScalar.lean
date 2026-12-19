import Holant.ClassicalToralSector
import Holant.MachineFuseTest
import Holant.MachineFuseMarginal
import Holant.ChannelFlagAxisRay

/-!
# Positive returns are scalar on registered positions

The physical density test is evaluated on a positive return after taking
the spectator trace. Full support and the translated line test force
the one-position density to be scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge Change Cook.Directed Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {C D X A B G : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} {h : History S}
  {P : Placement C D X} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype G] [AddCommGroup G]
  {U : Matrix X (A × B) ℂ} {W : Op X}

theorem scalar_of_copies (H : Physical S) (T : Projective A G) (hu : Uᴴ * U = 1)
    (hg : h.Copies P (fun g => Slot.action U (T.U g))) (hw : P.Allows S W)
    {R : Op A} (hr : R.PosDef) {z : ℂ} (hz : z ≠ 0)
    (he : left (Uᴴ * W * U) = z • R) :
    ∃ c : ℂ, R = c • (1 : Op A) := by
  have ht := hr.trace_pos
  let t := (trace R)⁻¹
  have a : (t • R).PosDef := hr.smul (inv_pos.mpr ht)
  have b : trace (t • R) = 1 := by
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  have g : T.DensityTest (t • R) := by
    apply History.shifted H T hu hg ((h.constant H hw).smul (t * z⁻¹))
    intro M
    rw [Matrix.smul_mul,Matrix.trace_smul,Slot.action_apply,Channel.expand,
      ← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
      Hilbert.tested_left,he,Matrix.smul_mul,Matrix.trace_smul,
      Matrix.smul_mul,Matrix.trace_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hz,mul_one]
  have eq := T.flat a b g
  have nt : t ≠ 0 := inv_ne_zero ht.ne'
  refine ⟨t⁻¹ * (Fintype.card A : ℂ)⁻¹,?_⟩
  rw [← smul_smul,← eq,inv_smul_smul₀ nt]

variable {I : Type} [Fintype I] [DecidableEq I]
    {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] [∀ i, DecidableEq (Y i)]
    {V : Matrix X (Config Y) ℂ}

theorem slot_scalar (H : Physical S) (i : I) (T : Projective (Y i) G)
    (hv : Vᴴ * V = 1) (hg : h.Copies P (fun g => Slot.action (Slot.chart V i) (T.U g)))
    (hw : P.Allows S W) (M : ∀ j, Op (Y j)) (hm : ∀ j, (M j).PosDef)
    {z : ℂ} (hz : 0 < z) (he : Vᴴ * W * V = z • kron M) :
    ∃ c : ℂ, M i = c • (1 : Op (Y i)) := by
  have ht : 0 < trace (restMap M i) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro x _
    change 0 < ∏ j : Other i, M j.val (x j) (x j)
    exact Finset.prod_pos fun j _ => (hm j.val).diag_pos
  refine scalar_of_copies H T (Slot.chart_iso hv i) hg hw (hm i) (mul_pos hz ht).ne' ?_
  have e : (Slot.chart V i)ᴴ * W * Slot.chart V i =
      (Vᴴ * W * V).submatrix (Slot.separate Y i).symm (Slot.separate Y i).symm := by
    ext a b
    rfl
  rw [e,he,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,left_smul,
    Filtration.Positive.slot_trace,smul_smul]

end Slot.Toral

end Holant.Pauli

