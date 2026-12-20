import Holant.MachineRegisteredIntegralPair
import Holant.MachineScanPlace
import Holant.MachineFibreSeedDetector

/-! Simultaneous integral representatives for a complete projective
alphabet. Their reductions span and retain every projective label. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

variable {X G K : Type} [Fintype X] [DecidableEq X]
  [Fintype G] [AddCommGroup G] [Field K]
  (T : Projective X G) (ν : Descent.Place K) {C C' : Op X}
  {P : G → Matrix (X × X) (X × X) K}

structure ReducedPacket (T : Projective X G) (ν : Descent.Place K) (C : Channel.Op X) where
  U : G → Matrix X X ν.A
  V : G → Matrix X X ν.A
  unit : U 0 = 1
  reverseUnit : V 0 = 1
  inverse : ∀ a,V a * U a = 1
  lead : ∀ a,∃ c : ℂ,c ≠ 0 ∧ (U a).map ν.A.subtype * C = c • (C * T.U a)
  span : ∀ A : Matrix X X K,∃ f : G → K,A = ∑ a,f a • (U a).map ν.reduce
  distinct : ∀ a b,(∃ z : K,(V a).map ν.reduce * (U b).map ν.reduce =
    z • (1 : Matrix X X K)) → a = b

end Holant.Pauli.Projective
