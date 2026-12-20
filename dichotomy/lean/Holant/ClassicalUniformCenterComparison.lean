import Holant.ClassicalComparison
import Holant.ClassicalUniformCenterPacketCorner

/-! The overlap test identifies complete centers obtained from
different fixed prefixes, so the common fold has one complete state. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel ClassicalSum UniformCenter
open scoped Classical

variable {X G H : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
  (T : Projective X G) (V : Projective X H)

theorem lineProjector_eq_of_multiple (g : G) (t : H) (c : ℂ)
    (eq : V.U t = c • T.U g) : V.lineProjector t = T.lineProjector g := by
  have phase : star c * c = 1 := by
    have unit := V.unit t
    rw [eq,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,T.unit] at unit
    apply smul_left_injective ℂ (show (1 : Op X) ≠ 0 from one_ne_zero)
    simpa [smul_smul] using unit
  have phase' : c * star c = 1 := by simpa [mul_comm] using phase
  rw [Projective.lineProjector,Projective.lineProjector,eq,UniformCenter.outer_smul,
    phase',one_smul]

/-- The two complete Pauli centers are equal even if their group labels
and phase representatives were obtained from different prefixes. -/
theorem pauliSpan_eq_of_comparison (tested : Tested (T.comparison V)) :
    pauliSpan T = pauliSpan V := by
  obtain ⟨e,coord⟩ := T.permute V tested
  have each (t : H) : V.lineProjector t = T.lineProjector (e t) := by
    obtain ⟨c,_,eq⟩ := coord t
    exact lineProjector_eq_of_multiple T V _ _ c eq
  unfold pauliSpan
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl (fun t _ => congrArg Channel.outer (each t).symm)

end Holant.Pauli.Projective

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel ClassicalSum UniformCenter
open scoped Classical

variable {X A B G H : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
  (U : Matrix X (A × B) ℂ) (T : Projective A G) (V : Projective A H)

omit [Fintype X] [DecidableEq X] [Nonempty B] in
theorem packet_center_eq_of_comparison (tested : Tested (T.comparison V)) :
    (∑ g,outer (packetLine U T g)) = ∑ t,outer (packetLine U V t) := by
  obtain ⟨e,coord⟩ := T.permute V tested
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨c,_,eq⟩ := coord t
  have line := Projective.lineProjector_eq_of_multiple T V (e t) t c eq
  simp only [packetLine,line]

end Holant.Pauli.Slot.Hilbert
