import Holant.MachineRouteSum
import Holant.MachineRoutePlace

/-! A routed sweep may use an independent line table whose sum detects
the same nonzero blocks. This permits redundant physical line names. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Routing
open Encoding Transitions ClassicalSum
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {d b w : ℕ}

structure WeightedRouted (w : ℕ) (K : Type) [Field K] (d b : ℕ) where
  P : Panel w
  base : P.row
  n : ℕ
  conditions : Fin n → Constraint P.S.D
  frame : P.choice → Option (Block P.wire K d b)
  line : P.choice → P.wire → K

namespace WeightedRouted
variable {K : Type} [Field K] (R : WeightedRouted w K d b)

abbrev scalar := ∑ c,Block.contraction (R.frame c)
abbrev sorts := Layout.sorts R.P.U.sort R.P.V.sort R.P.W.sort

variable [DecidableEq K]

def evaluate (m : ℕ) : K :=
  Layout.evaluate (D := R.P.D) (s := R.P.U.sort) (t := R.P.V.sort) (u := R.P.W.sort)
    R.P.S.L m R.base R.conditions R.line R.P.V.L.indices
    (R.P.jobs R.base) R.P.W.L.indices (Block.compute ∘ R.frame) R.P.U.L.indices

def Good : Prop :=
  R.P.Local ∧
  (∀ y : R.P.row,R.line (Layout.physical y) (Layout.lines y) ≠ 0 ↔
    ∀ i,(R.conditions i).test y = true) ∧
  (∀ c,(∑ l,R.line c l) ≠ 0 ↔ (∑ l,Block.lines (R.frame c) l) ≠ 0) ∧
  (∀ c,(∑ l,R.line c l) ≠ 0 →
    (Block.clear (R.frame c) ↔ ∀ j,(R.P.batch.trial j).accepts c)) ∧
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* ℂ) (ρ : A →+* K)
    (C : ClassicalSum.Family R.P.D), Function.Injective φ ∧ RowTestSupply ρ ∧
    (∀ i,C.Valid φ ρ R.sorts (R.conditions i)) ∧
    (∀ q,(C.integral φ).Realizes ρ R.sorts (R.P.constraint R.base q).rel) ∧
    C.residue φ ρ R.sorts (fun y : R.P.row => R.line (Layout.physical y) (Layout.lines y)) ∧
    C.residue φ ρ R.sorts (fun y : R.P.row => Block.contraction (R.frame (Layout.physical y)))

theorem correct [Fintype K] {p m : ℕ} [CharP K p]
    (hp : ∀ a,Fintype.card (R.P.D a) < p)
    (hm : ∀ a,Fintype.card (R.P.D a) ≤ m+1) (good : R.Good) :
    R.evaluate m = R.scalar := by
  obtain ⟨locality,support,detect,clear,A,_,_,φ,ρ,C,hφ,order,conditions,routes,lines,value⟩ := good
  have jobs : ∀ i,C.Valid φ ρ R.sorts (R.P.jobs R.base i) := by
    intro i
    exact ⟨R.P.sound R.base locality (R.P.batch.jobs.get i),routes _⟩
  have computed : C.residue φ ρ R.sorts
      (fun y : R.P.row => Block.compute (R.frame (Layout.physical y))) := by
    simpa only [Block.compute_correct] using value
  have live : ∀ c l,Block.compute (R.frame c) ≠ 0 ↔
      (∑ j,R.line c j) ≠ 0 ∧
        ∃ a,∀ i,(R.P.jobs R.base i).test (Layout.labels c l a) = true := by
    intro c l
    rw [Block.live_iff,← detect c]
    by_cases h : (∑ j,R.line c j) ≠ 0
    · exact and_congr Iff.rfl ((clear c h).trans (R.P.project R.base c l).symm)
    · simp [h]
  have result := Layout.evaluate_correct C φ ρ hφ hp order R.P.S.L hm R.base
    (a := R.line) (g := Block.compute ∘ R.frame) R.P.V.L.complete R.P.U.L.complete
    R.P.W.L.complete conditions jobs lines computed support live
  exact result.trans (Finset.sum_congr rfl (fun _ _ => Block.compute_correct _))

end WeightedRouted

namespace Routed

variable {K : Type} [Field K] [DecidableEq K] (R : Routed w K d b)

def weighted : WeightedRouted w K d b :=
  ⟨R.P,R.base,R.n,R.conditions,R.frame,Block.lines ∘ R.frame⟩

theorem weighted_good_iff : R.weighted.Good ↔ R.Good := by
  constructor
  · rintro ⟨locality,support,_,clear,data⟩
    exact ⟨locality,support,clear,data⟩
  · rintro ⟨locality,support,clear,data⟩
    exact ⟨locality,support,fun _ => Iff.rfl,clear,data⟩

end Routed

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x,Field (K x)]
  {e : Index K} {m : ℕ} {R : ∀ x,WeightedRouted w (K x) d b}

structure WeightedProgram (enc : X → Word) {K : X → Type} [∀ x,Field (K x)]
    (e : Index K) (R : ∀ x,WeightedRouted w (K x) d b) (m : ℕ) : Prop where
  routes : Presented enc (fun x => (R x).P) m
  base : Tape enc (fun x => (R x).P.S.row) (fun x => (R x).base)
  conditions : Constraints enc (fun x => (R x).P.S) (fun x => (R x).conditions)
  line : Lines enc (fun x => (R x).P.U) (fun x => (R x).P.V) e (fun x => (R x).line)
  entries : Blocks enc (fun x => (R x).P.U) (fun x => (R x).P.V) e (fun x => (R x).frame)

theorem Program.weighted [∀ x,Fintype (K x)] [∀ x,DecidableEq (K x)]
    {S : ∀ x,Routed w (K x) d b} (h : Program enc e S m)
    (g : e.RingOps false (fun _ => True) enc) :
    WeightedProgram enc e (fun x => (S x).weighted) m :=
  ⟨h.routes,h.base,h.lines,h.entries.lineEntries g,h.entries⟩

theorem WeightedProgram.sum [∀ x,Fintype (K x)] [∀ x,DecidableEq (K x)]
    {p : X → ℕ} [∀ x,CharP (K x) (p x)] (h : WeightedProgram enc e R m)
    (g : e.RingOps false (fun _ => True) enc) (hd : ∀ x,d < p x)
    (hw : ∀ x,w < p x) (good : ∀ x,(R x).Good) :
    e.Item false (fun _ => True) enc (fun x => (R x).scalar) := by
  have result := h.routes.physical.evaluateLayout h.routes.wires h.routes.extra g
    h.base h.conditions (h.routes.checks h.base) (f := fun x => (R x).line)
    (g := fun x => Block.compute ∘ (R x).frame) w (by exact h.line) (h.entries.entries g hd)
  exact result.cong (fun x => (R x).correct
    (fun i => lt_of_le_of_lt ((R x).P.card i) (hw x))
    (fun i => ((R x).P.card i).trans (Nat.le_succ _)) (good x))

end Holant.Oracle.Routing
