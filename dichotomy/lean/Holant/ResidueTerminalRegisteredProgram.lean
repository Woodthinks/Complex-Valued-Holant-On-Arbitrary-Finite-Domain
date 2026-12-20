import Holant.ResidueBookedMachine
import Holant.MachineJointConditions

/-! Use the very same registered constraints in the numerical sweep and
in the physical routed certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Modular.LiveRouted
open Oracle Oracle.Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {w d b n : ℕ} {K : Type} [Field K] [DecidableEq K]
  (P : Panel w) (frame : P.choice → Option (Block P.wire K d b))
  (base : P.row) (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)

def ofRegistered : LiveRouted P frame :=
  ⟨base,n,P.registeredConditions base scope value⟩

theorem ofRegistered_routed :
    (ofRegistered P frame base scope value).routed = P.terminalRoute base scope value frame := rfl

end Holant.Oracle.Modular.LiveRouted

namespace Holant.Oracle.Routing.Presented
open Oracle Oracle.Modular ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X : Type} {enc : X → Word} {w m d b : ℕ} {P : X → Panel w}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,DecidableEq (K x)]
  {frame : ∀ x,(P x).choice → Option (Block (P x).wire (K x) d b)}
  {n : X → ℕ} {base : ∀ x,(P x).row} {scope : ∀ x,Fin (n x) → List (P x).S.I}
  {value : ∀ x,Fin (n x) → (P x).row → K x} (presented : Presented enc P m)

include presented in
theorem registeredLive_constraints (baseRead : Tape enc (fun x => (P x).S.row) base)
    (count : Counts enc n) {width : ℕ} (short : ∀ x i,(scope x i).length ≤ width)
    (scopeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Tape code (fun y => Tape.array (P (r y)).S.name) (fun y => scope (r y) (i y)))
    (testRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Checkable code (fun y => (P (r y)).S) (fun y z => decide (value (r y) (i y) z ≠ 0))) :
    Constraints enc (fun x => (P x).S)
      (fun x => (LiveRouted.ofRegistered (P x) (frame x) (base x) (scope x) (value x)).conditions) :=
  presented.registeredConditions_read baseRead count short scopeRead testRead

end Holant.Oracle.Routing.Presented
