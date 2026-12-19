import Holant.MachineRegisteredConditions
import Holant.MachineRoutePlace

/-! The registered and pure tests certify a single routed table.
The local registered probes only need to detect nonzero entries. The
coefficient table and the ordinary contraction use the same frame. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Oracle.Routing.Panel
open ClassicalSum Descent
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {K L : Type} [Field K] [DecidableEq K] [Field L] {w d b p n : ℕ}
  [CharP L p] (P : Panel w) (base : P.row)
  (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)
  (frame : P.choice → Option (Block P.wire K d b))

def terminalRoute : Routed w K d b :=
  ⟨P,base,n,P.registeredConditions base scope value,frame⟩

theorem terminalRoute_good (v : Place L) (j : K →+* L) (hp : p.Prime) (hv : v.Rational p)
    (C : ClassicalSum.Family P.D) (hloc : P.Local)
    (depends : ∀ i (x y : P.row), (∀ a ∈ scope i,x a = y a) → value i x = value i y)
    (tested : ∀ i,(C.integral v.A.subtype).Realizes v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) {y | value i y ≠ 0})
    (support : ∀ y : P.row,
      Block.lines (frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔ (∏ i,value i y) ≠ 0)
    (pure : ∀ a, (∑ t,Block.lines (frame a) t) ≠ 0 →
      (Block.clear (frame a) ↔ ∀ q,(P.batch.trial q).accepts a))
    (trials : ∀ q,(C.integral v.A.subtype).Realizes v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (P.constraint base q).rel)
    (lines : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (Block.lines (frame (Layout.physical y)) (Layout.lines y))))
    (scalar : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (Block.contraction (frame (Layout.physical y))))) :
    (P.terminalRoute base scope value frame).Good := by
  apply Routed.good_of_place _ v j hp hv C hloc _ pure _ trials lines scalar
  · exact fun y => (support y).trans (P.registeredConditions_iff base scope value y).symm
  · intro i
    refine ⟨Constraint.bounded_sound P.S.L base ?_,?_⟩
    · intro x y h
      exact congrArg (fun z : K => decide (z ≠ 0)) (depends i x y h)
    · have he : (P.registeredConditions base scope value i).rel = {y | value i y ≠ 0} := by
        ext y
        exact decide_eq_true_iff
      exact he.symm ▸ tested i

end Holant.Oracle.Routing.Panel
