import Holant.ResidueTerminalWeightedContraction
import Holant.MachineWeightedProbeConditions
import Holant.ResidueTerminalRegisteredProgram

/-! The weighted terminal program uses the same registered constraints
as the physical probe certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Modular.WeightedLiveRouted
open Oracle Oracle.Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {w d b n : ℕ} {K : Type} [Field K] [DecidableEq K]
  (P : Panel w) (frame : P.choice → Option (Block P.wire K d b))
  (base : P.row) (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)
  (line : P.choice → P.wire → K)

def ofRegistered : WeightedLiveRouted P frame :=
  ⟨base,n,P.registeredConditions base scope value,line⟩

theorem ofRegistered_routed :
    (ofRegistered P frame base scope value line).routed =
      P.weightedTerminalRoute base scope value frame line := rfl

end Holant.Oracle.Modular.WeightedLiveRouted

namespace Holant.Oracle.Routing.Presented
open Oracle Oracle.Modular ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X : Type} {enc : X → Word} {w m d b : ℕ} {P : X → Panel w}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,DecidableEq (K x)]
  {frame : ∀ x,(P x).choice → Option (Block (P x).wire (K x) d b)}
  {n : X → ℕ} {base : ∀ x,(P x).row} {scope : ∀ x,Fin (n x) → List (P x).S.I}
  {value : ∀ x,Fin (n x) → (P x).row → K x}
  {line : ∀ x,(P x).choice → (P x).wire → K x} (presented : Presented enc P m)

include presented in
theorem weightedRegisteredLive_constraints (baseRead : Tape enc (fun x => (P x).S.row) base)
    (count : Counts enc n) {width : ℕ} (short : ∀ x i,(scope x i).length ≤ width)
    (scopeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Tape code (fun y => Tape.array (P (r y)).S.name) (fun y => scope (r y) (i y)))
    (testRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Checkable code (fun y => (P (r y)).S) (fun y z => decide (value (r y) (i y) z ≠ 0))) :
    Constraints enc (fun x => (P x).S)
      (fun x => (WeightedLiveRouted.ofRegistered (P x) (frame x) (base x) (scope x)
        (value x) (line x)).conditions) :=
  presented.registeredConditions_read baseRead count short scopeRead testRead

end Holant.Oracle.Routing.Presented
