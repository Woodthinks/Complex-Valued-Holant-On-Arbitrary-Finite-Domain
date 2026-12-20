import Holant.MachineRegisteredWeighted
import Holant.MachineWeightedProbeConditions

/-! A registered support test runs on the selected sector coordinates.
Spectator coordinates are reset for the numerical block query and stay
free in the classical family. Only the support of each local coefficient
needs a physical probe. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Routing.Panel
open ClassicalSum Descent
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {w d b p n : ℕ} {K L : Type} [Field K] [DecidableEq K] [Field L]
  (P : Panel w) (B : P.choice → Option (Block P.wire K d b))
  (R : P.choice → RegisteredReset P.wire)

/-- The test for the canonically padded frame can separately impose the
representative condition. The free table no longer needs that condition. -/
theorem repeatedLines_support (test : P.choice → P.wire → Prop)
    (canonical : ∀ c l,Block.lines (B c) l ≠ 0 ↔ (R c).reset l = l ∧ test c l)
    (invariant : ∀ c l,test c ((R c).reset l) ↔ test c l) :
    (∀ c l,Block.lines (B c) l ≠ 0 → (R c).reset l = l) ∧
      ∀ c l,P.repeatedLines B R c l ≠ 0 ↔ test c l := by
  refine ⟨fun c l live => ((canonical c l).mp live).1,fun c l => ?_⟩
  rw [repeatedLines,canonical,and_iff_right ((R c).reset_idempotent l),invariant]

variable [CharP K p] [CharP L p] (base : P.row)
  (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)

/-- A local support realizer supplies its own zero-one residue probe.
The coefficient residue may instead be proved by a single global
observable, so local choices of reciprocal scalars are harmless. -/
theorem repeatedRoute_good (v : Place L) (j : K →+* L) (hp : p.Prime)
    (hv : v.Rational p) (small : w < p) (C : ClassicalSum.Family P.D) (hloc : P.Local)
    (depends : ∀ i (x y : P.row),(∀ a ∈ scope i,x a = y a) → value i x = value i y)
    (tested : ∀ i,(C.integral v.A.subtype).Realizes v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) {y | value i y ≠ 0})
    (fixed : ∀ c l,Block.lines (B c) l ≠ 0 → (R c).reset l = l)
    (support : ∀ y : P.row,
      P.repeatedLines B R (Layout.physical y) (Layout.lines y) ≠ 0 ↔ ∀ i,value i y ≠ 0)
    (clear : ∀ c,(∑ l,Block.lines (B c) l) ≠ 0 →
      (Block.clear (B c) ↔ ∀ q,(P.batch.trial q).accepts c))
    (trials : ∀ q,(C.integral v.A.subtype).Realizes v.reduce
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (P.constraint base q).rel)
    (lines : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (P.repeatedLines B R (Layout.physical y) (Layout.lines y))))
    (scalar : C.residue v.A.subtype v.reduce (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y : P.row => j (Block.contraction (B (Layout.physical y))))) :
    (P.weightedTerminalRoute base scope value B (P.repeatedLines B R)).Good := by
  let indicator (s : Set P.row) (y : P.row) : L := if y ∈ s then 1 else 0
  let probe (i : Fin n) := indicator {y | value i y ≠ 0}
  have detect := P.repeatedLines_detect B R base small fixed
  refine P.weightedTerminalRoute_good_of_probes base scope value B (P.repeatedLines B R)
    v j hp hv C hloc depends probe ?_ ?_ ?_ detect ?_ trials lines scalar
  · intro i y
    by_cases h : value i y = 0 <;> simp [probe,indicator,h]
  · exact fun i => C.residue_of_realizes v.A.subtype v.reduce (tested i)
  · intro y
    rw [support,Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,true_implies]
  · exact fun c live => clear c ((detect c).mp live)

end Holant.Oracle.Routing.Panel

namespace Holant.Oracle.Blocks
open ClassicalSum Routing
open scoped Classical
attribute [local instance] tupleSort ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {w d b : ℕ} {P : X → Panel w}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)] [∀ x,DecidableEq (K x)]
  {e : Index K} {B : ∀ x,(P x).choice → Option (Block (P x).wire (K x) d b)}

/-- A single letter transducer suffices for the entire repeated line program. -/
theorem repeatedLines_of_cells (ops : e.RingOps false (fun _ => True) enc)
    (blocks : Blocks enc (fun x => (P x).U) (fun x => (P x).V) e B)
    (catalog : Catalogued enc (fun x => (P x).V.schema) w)
    (R : ∀ x,(P x).choice → RegisteredReset (P x).wire)
    (cell : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y,(P (r y)).choice)
      (l : ∀ y,(P (r y)).wire) (i : ∀ y,(P (r y)).V.I),
      Computes code (fun y => enc (r y)) →
      Tape code (fun y => (P (r y)).U.schema.row) v →
      Tape code (fun y => (P (r y)).V.name) i →
      Tape code (fun y => (P (r y)).V.letter (i y)) (fun y => l y (i y)) →
      Tape code (fun y => (P (r y)).V.letter (i y))
        (fun y => (R (r y) (v y)).reset (l y) (i y))) :
    Lines enc (fun x => (P x).U) (fun x => (P x).V) e
      (fun x => (P x).repeatedLines (B x) (R x)) := by
  apply repeatedLines_read (P := P) ops blocks R
  intro Y code r v l hr hv hl
  apply (catalog.read r hr).row
  intro Z src t i ht hi
  have h := hr.read t ht
  exact cell (r ∘ t) (fun z => v (t z)) (fun z => l (t z)) i h (hv.read t ht) hi
    ((catalog.read (r ∘ t) h).cell (hl.read t ht) hi)

end Holant.Oracle.Blocks
