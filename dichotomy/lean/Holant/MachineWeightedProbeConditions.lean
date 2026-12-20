import Holant.MachineRouteWeightedPlace
import Holant.MachineJointProbeConditions

/-! Local physical probes certify the support of a weighted line table. -/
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
  (frame : P.choice → Option (Block P.wire K d b)) (line : P.choice → P.wire → K)

def weightedTerminalRoute : WeightedRouted w K d b :=
  ⟨P,base,n,P.registeredConditions base scope value,frame,line⟩

theorem weightedTerminalRoute_good_of_probes (v : Place L) (j : K →+* L)
    (hp : p.Prime) (hv : v.Rational p) (C : ClassicalSum.Family P.D) (hloc : P.Local)
    (depends : ∀ i (x y : P.row),(∀ a ∈ scope i,x a = y a) → value i x = value i y)
    (probe : Fin n → P.row → L)
    (agree : ∀ i y,probe i y ≠ 0 ↔ value i y ≠ 0)
    (physical : ∀ i,C.residue v.A.subtype v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (probe i))
    (support : ∀ y : P.row,line (Layout.physical y) (Layout.lines y) ≠ 0 ↔ (∏ i,value i y) ≠ 0)
    (detect : ∀ c,(∑ l,line c l) ≠ 0 ↔ (∑ l,Block.lines (frame c) l) ≠ 0)
    (pure : ∀ c,(∑ l,line c l) ≠ 0 →
      (Block.clear (frame c) ↔ ∀ q,(P.batch.trial q).accepts c))
    (trials : ∀ q,(C.integral v.A.subtype).Realizes v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (P.constraint base q).rel)
    (lines : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (line (Layout.physical y) (Layout.lines y))))
    (scalar : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (Block.contraction (frame (Layout.physical y))))) :
    (P.weightedTerminalRoute base scope value frame line).Good := by
  apply WeightedRouted.good_of_place _ v j hp hv C hloc _ detect pure _ trials lines scalar
  · intro y
    exact (support y).trans (P.registeredConditions_iff base scope value y).symm
  · intro i
    refine ⟨Constraint.bounded_sound P.S.L base ?_,?_⟩
    · intro x y h
      exact congrArg (fun z : K => decide (z ≠ 0)) (depends i x y h)
    · have same : (P.registeredConditions base scope value i).rel = {y | probe i y ≠ 0} := by
        ext y
        change decide (value i y ≠ 0) = true ↔ probe i y ≠ 0
        exact decide_eq_true_iff.trans (agree i y).symm
      change (C.integral v.A.subtype).Realizes v.reduce
        (Layout.sorts P.U.sort P.V.sort P.W.sort)
        (P.registeredConditions base scope value i).rel
      rw [same]
      exact C.realizes_of_residue v.A.subtype v.reduce Subtype.val_injective (physical i)

end Holant.Oracle.Routing.Panel
