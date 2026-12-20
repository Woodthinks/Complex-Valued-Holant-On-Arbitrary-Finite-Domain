import Holant.MachineRouteWeightedSum

/-! Restrict the common physical residue family to the numerical field
for an independent weighted line table. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Routing.WeightedRouted
open ClassicalSum ClassicalSum.Family Descent
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {K L : Type} [Field K] [DecidableEq K] [Field L] {w d b p : ℕ}
  [CharP L p] (R : WeightedRouted w K d b) (v : Place L) (j : K →+* L)

theorem good_of_place (hp : p.Prime) (hv : v.Rational p)
    (C : ClassicalSum.Family R.P.D) (hloc : R.P.Local)
    (support : ∀ y : R.P.row,R.line (Layout.physical y) (Layout.lines y) ≠ 0 ↔
      ∀ i,(R.conditions i).test y = true)
    (detect : ∀ c,(∑ l,R.line c l) ≠ 0 ↔ (∑ l,Block.lines (R.frame c) l) ≠ 0)
    (clear : ∀ c,(∑ l,R.line c l) ≠ 0 →
      (Block.clear (R.frame c) ↔ ∀ i,(R.P.batch.trial i).accepts c))
    (conditions : ∀ i,C.Valid v.A.subtype v.reduce R.sorts (R.conditions i))
    (routes : ∀ q,(C.integral v.A.subtype).Realizes v.reduce R.sorts (R.P.constraint R.base q).rel)
    (lines : C.residue v.A.subtype v.reduce R.sorts
      (fun y : R.P.row => j (R.line (Layout.physical y) (Layout.lines y))))
    (value : C.residue v.A.subtype v.reduce R.sorts
      (fun y : R.P.row => j (Block.contraction (R.frame (Layout.physical y))))) : R.Good := by
  let A := residueDomain v.reduce j
  let φ : A →+* ℂ := v.A.subtype.comp A.subtype
  let ρ := residueRestrict v.reduce j
  refine ⟨hloc,support,detect,clear,A,inferInstance,inferInstance,φ,ρ,C,?_,?_,?_,?_,?_,?_⟩
  · exact Subtype.val_injective.comp Subtype.val_injective
  · exact restrict_rationalOrder v.reduce j (v.rationalOrder hp hv)
  · intro i
    exact ⟨(conditions i).1,C.realizes_restrict v.reduce j v.A.subtype (conditions i).2⟩
  · intro q
    exact C.realizes_restrict v.reduce j v.A.subtype (routes q)
  · exact C.residue_restrict v.reduce j v.A.subtype lines
  · exact C.residue_restrict v.reduce j v.A.subtype value

end Holant.Oracle.Routing.WeightedRouted
