import Holant.MachineTerminalPortSlotGauge
import Holant.MachineTerminalJointGaugeAction

/-! Both orientations use the same sector gauge: the opposite side
uses the transpose of its reciprocal slot matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {I J D K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [Field K] {A : J → Type} [∀ j,Fintype (A j)]
  (side : I → Bool) (U U' : I → Matrix D (∀ j,A j) K)
  (V V' : I → Matrix (∀ j,A j) D K)
  (c : I → K) (X Z : I → ∀ j,Matrix (A j) (A j) K)

def orientedSlotGauge (i : I) (j : J) : Matrix (A j) (A j) K :=
  if side i then (Z i j)ᵀ else X i j

def orientedSlotScale (i : I) : K := if side i then (c i)⁻¹ else c i

omit [Fintype I] [DecidableEq I] [DecidableEq J] [(j : J) → Fintype (A j)] in
theorem portChange_from_joint
    (forward : ∀ i,V' i * U i = c i • kron (X i))
    (backward : ∀ i,V i * U' i = (c i)⁻¹ • kron (Z i)) :
    ∀ i,portChange side U V U' V' i =
      orientedSlotScale side c i • kron (orientedSlotGauge side X Z i) := by
  intro i
  ext a b
  by_cases h : side i
  · simp [portChange,orientedSlotScale,orientedSlotGauge,h,backward,kron]
  · simp [portChange,orientedSlotScale,orientedSlotGauge,h,forward,kron]

end Holant.Channel.Filtration.Physical
