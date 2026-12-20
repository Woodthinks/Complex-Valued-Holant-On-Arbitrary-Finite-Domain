import Holant.MachineJointConditions
import Holant.ClassicalResidueIndicator

/-! Registered support can be certified by any physical residue probe
with the same nonzero set as the local numerical factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Routing.Panel
open ClassicalSum Descent
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {K L : Type} [Field K] [DecidableEq K] [Field L] {w d b p n : ℕ}
  [CharP L p] (P : Panel w) (base : P.row)
  (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)
  (frame : P.choice → Option (Block P.wire K d b))

theorem terminalRoute_good_of_probes (v : Place L) (j : K →+* L)
    (hp : p.Prime) (hv : v.Rational p) (C : ClassicalSum.Family P.D) (hloc : P.Local)
    (depends : ∀ i (x y : P.row), (∀ a ∈ scope i,x a = y a) → value i x = value i y)
    (probe : Fin n → P.row → L)
    (agree : ∀ i y,probe i y ≠ 0 ↔ value i y ≠ 0)
    (physical : ∀ i,C.residue v.A.subtype v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (probe i))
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
  apply P.terminalRoute_good base scope value frame v j hp hv C hloc depends ?_
    support pure trials lines scalar
  intro i
  have sets : {y : P.row | probe i y ≠ 0} = {y | value i y ≠ 0} :=
    Set.ext (agree i)
  rw [← sets]
  exact C.realizes_of_residue v.A.subtype v.reduce Subtype.val_injective (physical i)

end Holant.Oracle.Routing.Panel
