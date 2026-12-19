import Holant.MachinePreparedRegistered
import Holant.MachineRouteIncidences
import Holant.ScalarRegisteredResidue

/-! Test each registered factor at its own vertex. The executable
constraint uses only the physical and line labels at that vertex. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Routing.Panel

open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {w : ℕ} (P : Panel w) {n : ℕ} {K A : Type} [Field K] [DecidableEq K]
  (base : P.row) (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)

def registeredConditions : Fin n → Constraint P.S.D :=
  fun i => Constraint.bounded P.S.L base (scope i) (fun y => decide (value i y ≠ 0))

theorem registeredConditions_iff (y : P.row) :
    (∀ i, (P.registeredConditions base scope value i).test y = true) ↔
      (∏ i,value i y) ≠ 0 := by
  simp only [registeredConditions,Constraint.bounded,decide_eq_true_eq,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies]

theorem registeredConditions_support {d b : ℕ} (frame : P.choice → Option (Block P.wire K d b))
    (product : ∀ y : P.row, Block.lines (frame (Layout.physical y)) (Layout.lines y) = ∏ i,value i y) (y : P.row) :
    Block.lines (frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔
      ∀ i, (P.registeredConditions base scope value i).test y = true := by
  rw [product y]
  exact (P.registeredConditions_iff base scope value y).symm

variable [CommRing A] [Fintype K] (C : ClassicalSum.Family P.D) (φ : A →+* ℂ) (ρ : A →+* K)

theorem registeredConditions_valid
    (depends : ∀ i (x y : P.row), (∀ j ∈ scope i, x j = y j) → value i x = value i y)
    (fiber : ∀ i,C.residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort) (value i)) :
    ∀ i,C.Valid φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort) (P.registeredConditions base scope value i) := by
  intro i
  refine ⟨Constraint.bounded_sound P.S.L base ?_,?_⟩
  · intro x y h
    exact congrArg (fun t : K => decide (t ≠ 0)) (depends i x y h)
  · obtain ⟨f,hf,eq⟩ := fiber i
    have relation : (P.registeredConditions base scope value i).rel =
        {x | ρ (f x) ≠ 0} := by
      ext x
      change decide (value i x ≠ 0) = true ↔ _
      rw [decide_eq_true_eq,congrFun eq x]
      rfl
    exact relation.symm ▸ (C.integral φ).support ρ hf

/-- The local probe can be a squared contraction. Only its support needs to agree
with the numerical registered factor used by the bounded constraint. -/
theorem registeredConditions_valid_of_support
    (depends : ∀ i (x y : P.row), (∀ j ∈ scope i, x j = y j) → value i x = value i y)
    (probe : Fin n → P.row → K)
    (agree : ∀ i x, probe i x ≠ 0 ↔ value i x ≠ 0)
    (fiber : ∀ i,C.residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort) (probe i)) :
    ∀ i,C.Valid φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort) (P.registeredConditions base scope value i) := by
  intro i
  refine ⟨Constraint.bounded_sound P.S.L base ?_,?_⟩
  · intro x y h
    exact congrArg (fun t : K => decide (t ≠ 0)) (depends i x y h)
  · obtain ⟨f,hf,eq⟩ := fiber i
    have relation : (P.registeredConditions base scope value i).rel =
        {x | ρ (f x) ≠ 0} := by
      ext x
      change decide (value i x ≠ 0) = true ↔ _
      rw [decide_eq_true_eq,← agree i x,congrFun eq x]
      rfl
    exact relation.symm ▸ (C.integral φ).support ρ hf

omit [Fintype K] in
theorem registeredLines_residue {d b : ℕ} (frame : P.choice → Option (Block P.wire K d b))
    (product : ∀ y : P.row, Block.lines (frame (Layout.physical y)) (Layout.lines y) = ∏ i,value i y)
    (fiber : ∀ i,C.residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort) (value i)) :
    C.residue φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun y => Block.lines (frame (Layout.physical y)) (Layout.lines y)) := by
  rw [show (fun y => Block.lines (frame (Layout.physical y)) (Layout.lines y)) =
    (fun y => ∏ i,value i y) from funext product]
  exact C.residue_prod φ ρ value fiber

end Holant.Oracle.Routing.Panel

namespace Holant.Oracle.Routing.Presented

open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X : Type} {enc : X → Word} {w m : ℕ} {P : X → Panel w}
  (h : Presented enc P m) {n : X → ℕ}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,DecidableEq (K x)]
  {base : ∀ x,(P x).row} {scope : ∀ x,Fin (n x) → List (P x).S.I}
  {value : ∀ x,Fin (n x) → (P x).row → K x} {width : ℕ}

include h in
theorem registeredConditions_read (baseRead : Tape enc (fun x => (P x).S.row) base)
    (count : Counts enc n) (short : ∀ x i,(scope x i).length ≤ width)
    (scopeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Tape code (fun y => Tape.array (P (r y)).S.name) (fun y => scope (r y) (i y)))
    (testRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Checkable code (fun y => (P (r y)).S) (fun y z => decide (value (r y) (i y) z ≠ 0))) :
    Constraints enc (fun x => (P x).S) (fun x => (P x).registeredConditions (base x) (scope x) (value x)) where
  count := count
  get r i hr hi :=
    ((h.read r hr).catalog).bounded (baseRead.read r hr) (scopeRead r i hr hi)
      (fun y => short (r y) (i y)) (testRead r i hr hi)

end Holant.Oracle.Routing.Presented

namespace Holant.Channel.Filtration.Data

open Oracle Oracle.Book Oracle.Routing

variable {D : Type} [Fintype D] {w : ℕ} (d : Data D) (P : Panel w)
  (physical : d.C → P.inputs.I) (lines : d.C → List P.lines.I)

def vertexRegisteredScope (v : d.W) : List P.S.I :=
  ((d.vertexWires v).map (Sum.inl ∘ physical)) ++
    (((d.vertexWires v).flatMap lines).map (Sum.inr ∘ Sum.inl))

variable {X : Type} {enc : X → Word} {S : X → Data D} {P' : X → Panel w}
  {physical' : ∀ x,(S x).C → (P' x).inputs.I} {lines' : ∀ x,(S x).C → List (P' x).lines.I}
  {v : ∀ x,(S x).W}

theorem InputData.vertex_registered_scope (data : InputData enc S)
    (node : Read enc (fun x => (S x).nodes) v)
    (physicalRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (c : ∀ y,(S (r y)).C),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires) c →
      Tape code (fun y => (P' (r y)).inputs.name) (fun y => physical' (r y) (c y)))
    (linesRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (c : ∀ y,(S (r y)).C),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires) c →
      Tape code (fun y => Tape.array (P' (r y)).lines.name) (fun y => lines' (r y) (c y))) :
    Tape enc (fun x => Tape.array (P' x).S.name)
      (fun x => (S x).vertexRegisteredScope (P' x) (physical' x) (lines' x) (v x)) := by
  apply Tape.append
  · apply (data.vertex_wires node).map
    intro Y code r c hr hc
    exact (physicalRead r c hr hc).inl _
  · apply ((data.vertex_wires node).flatMap (b := fun x => (P' x).lines.name) (f := lines') (fun r c hr hc => linesRead r c hr hc)).map
    exact fun r _ _ hi => (hi.inl _).inr _

end Holant.Channel.Filtration.Data
