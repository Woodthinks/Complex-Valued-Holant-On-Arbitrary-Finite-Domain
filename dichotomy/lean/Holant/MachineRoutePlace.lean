import Holant.MachineRouteSum
import Holant.ClassicalPlaceOrder
import Holant.ClassicalResidueRestriction

/-! Correctness certificates can be constructed over the chosen complex
place and restricted together to the numerical route field. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Oracle.Routing.Routed
open ClassicalSum ClassicalSum.Family Descent
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {K L : Type} [Field K] [DecidableEq K] [Field L] {w d b p : ℕ}
  [CharP L p] (R : Routed w K d b) (v : Place L) (j : K →+* L)

theorem good_of_place (hp : p.Prime) (hv : v.Rational p)
    (C : ClassicalSum.Family R.P.D) (hloc : R.P.Local)
    (hsupport : ∀ y : R.P.row, Block.lines (R.frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔
      ∀ i, (R.conditions i).test y = true)
    (hclear : ∀ c, (∑ l,Block.lines (R.frame c) l) ≠ 0 →
      (Block.clear (R.frame c) ↔ ∀ i,(R.P.batch.trial i).accepts c))
    (hconditions : ∀ i,C.Valid v.A.subtype v.reduce R.sorts (R.conditions i))
    (hroute : ∀ q,(C.integral v.A.subtype).Realizes v.reduce R.sorts (R.P.constraint R.base q).rel)
    (hlines : C.residue v.A.subtype v.reduce R.sorts (fun y : R.P.row =>
      j (Block.lines (R.frame (Layout.physical y)) (Layout.lines y))))
    (hvalue : C.residue v.A.subtype v.reduce R.sorts (fun y : R.P.row =>
      j (Block.contraction (R.frame (Layout.physical y))))) : R.Good := by
  let A := residueDomain v.reduce j
  let φ : A →+* ℂ := v.A.subtype.comp A.subtype
  let ρ := residueRestrict v.reduce j
  refine ⟨hloc,hsupport,hclear, A,inferInstance,inferInstance,φ,ρ,C,?_ ,?_,?_,?_,?_,?_⟩
  · exact Subtype.val_injective.comp Subtype.val_injective
  · exact restrict_rationalOrder v.reduce j (v.rationalOrder hp hv)
  · intro i
    exact ⟨(hconditions i).1,C.realizes_restrict v.reduce j v.A.subtype (hconditions i).2⟩
  · intro q
    exact C.realizes_restrict v.reduce j v.A.subtype (hroute q)
  · exact C.residue_restrict v.reduce j v.A.subtype hlines
  · exact C.residue_restrict v.reduce j v.A.subtype hvalue

end Holant.Oracle.Routing.Routed
