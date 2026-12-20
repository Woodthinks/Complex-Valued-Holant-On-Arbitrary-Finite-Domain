import Holant.MachineFibrePanelPairs
import Holant.MachineTerminalBlockProduction

/-! The registered and pure programs use the same placed fibre. Occupied
choices expose the assembled register lines. A missing local coefficient
table gives the zero block, even before a line query is made. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Blocks
open ClassicalSum Quadratic.Mixed.WeylNetwork Chart Routing
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {w : ℕ} (P : X → Panel w)
  {K L Ω : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Field (Ω x)]
  [∀ x,Algebra (K x) (L x)] [∀ x,Algebra (K x) (Ω x)]
  {f : Index L} {p : X → ℕ} [∀ x,CharP (L x) (p x)] {d a b : ℕ}
  {R : ∀ q : Query (fun x => (P x).U),Fibre (K q.1)}
  {c : ∀ i : Active (fun x => (P x).U) (occupied R),(R i.val).Valid d a (Ω i.val.1)}
  {θ : ∀ x,L x →ₐ[K x] Ω x} {hp : ∀ x,d < p x}
  (F : ∀ i : Active (fun x => (P x).U) (occupied R),
    Fibre.Placed (c i) (θ i.val.1) (hp i.val.1))
  (N : ∀ i,(F i).A.register.Naming (P i.val.1).wire d b)

def panelFrame (x : X) (z : (P x).choice) : Option (Block (P x).wire (L x) d b) :=
  frame (fun x => (P x).U) (fun x => (P x).V) (occupied R)
    (fun i => (F i).block (N i)) x z

theorem panelFrame_active (i : Active (fun x => (P x).U) (occupied R)) :
    panelFrame P F N i.val.1 i.val.2 = some ((F i).block (N i)) := by
  rw [panelFrame,frame,dite_eq_left i.property]

theorem panelFrame_blank (x : X) (z : (P x).choice) (dead : ¬ occupied R ⟨x,z⟩) :
    panelFrame P F N x z = none := by
  rw [panelFrame,frame,dite_eq_right dead]

variable [∀ x,DecidableEq (L x)]

theorem panelFrame_lines (i : Active (fun x => (P x).U) (occupied R)) (u : (P i.val.1).wire) :
    Block.lines (panelFrame P F N i.val.1 i.val.2) u =
      ((F i).A.register.assemble (N i)).line u := by
  rw [panelFrame_active]
  rfl

theorem panelFrame_live (x : X) (z : (P x).choice)
    (h : (∑ u,Block.lines (panelFrame P F N x z) u) ≠ 0) : occupied R ⟨x,z⟩ := by
  by_contra dead
  simp [panelFrame_blank P F N x z dead,Block.lines] at h

variable [∀ x,DecidableEq (K x)] [∀ x,CharP (K x) (p x)]

/-- The three block obligations of a weighted terminal contraction. Each
route comparison is required only for an occupied choice. -/
theorem terminal_panel
    (active : Tests (queryCode (fun x => (P x).U) enc) (occupied R))
    (data : Fibre.Generated (activeCode (fun x => (P x).U) (occupied R) enc)
      (f.pull (origin (fun x => (P x).U) (occupied R))) F)
    (ops : f.RingOps false (fun _ => True) enc)
    (labels : ∀ {Y : Type} {code : Y → Word}
      (t : Y → Active (fun x => (P x).U) (occupied R))
      (l : ∀ y,(P (t y).val.1).wire),
      Computes code (fun y => activeCode (fun x => (P x).U) (occupied R) enc (t y)) →
      Tape code (fun y => (P (t y).val.1).V.schema.row) l →
      Register.Decode code (f.pull (fun y => (t y).val.1))
        (fun y => (F (t y)).A.register) (fun y => (F (t y)).A.letters) (fun y => N (t y)) l)
    (positive : 0 < d)
    (tiles : ∀ i : Active (fun x => (P x).U) (occupied R),
      ∀ v,Fibre.TerminalComparison (R i.val) (Ω i.val.1) v)
    (pairs : ∀ i : Active (fun x => (P x).U) (occupied R),
      Nonempty (Fibre.PanelPairs (P i.val.1) i.val.2 (tiles i)))
    (value : ∀ x,(P x).choice → K x)
    (exactValue : ∀ x z,(R ⟨x,z⟩).value = value x z) :
    let B := panelFrame P F N
    Blocks enc (fun x => (P x).U) (fun x => (P x).V) f B ∧
      (∀ x z,(∑ u,Block.lines (B x z) u) ≠ 0 →
        (Block.clear (B x z) ↔ ∀ t,((P x).batch.trial t).accepts z)) ∧
      ∀ x z,Block.contraction (B x z) = algebraMap (K x) (L x) (value x z) := by
  obtain ⟨program,scalar⟩ := sharedFibres (R := R) (V := fun x => (P x).V) active data ops N labels
  refine ⟨program,?_,?_⟩
  · intro x z live
    have h := panelFrame_live P F N x z live
    let i : Active (fun x => (P x).U) (occupied R) := ⟨⟨x,z⟩,h⟩
    obtain ⟨actual⟩ := pairs i
    change Block.clear (panelFrame P F N i.val.1 i.val.2) ↔ _
    rw [panelFrame_active]
    apply actual.clear positive (F i) (N i)
    rw [← panelFrame_active]
    exact live
  · intro x z
    exact (scalar x z).trans (congrArg (algebraMap (K x) (L x)) (exactValue x z))

end Holant.Oracle.Blocks
