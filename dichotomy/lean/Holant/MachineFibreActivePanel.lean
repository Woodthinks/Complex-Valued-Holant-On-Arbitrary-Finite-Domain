import Holant.MachineFibrePanelPairs
import Holant.MachineTerminalBlockProduction

/-! Run a solver only on the choices where all local tables are live.
An inactive choice has no physical wiring or packet data to decode. -/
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
  (present : Query (fun x => (P x).U) → Prop)
  {R : ∀ q : Active (fun x => (P x).U) present,Fibre (K q.val.1)}
  {c : ∀ i : Active (fun x => (P x).U) present,(R i).Valid d a (Ω i.val.1)}
  {θ : ∀ x,L x →ₐ[K x] Ω x} {hp : ∀ x,d < p x}
  (F : ∀ i : Active (fun x => (P x).U) present,
    Fibre.Placed (c i) (θ i.val.1) (hp i.val.1))
  (N : ∀ i,(F i).A.register.Naming (P i.val.1).wire d b)

def liveFrame (x : X) (z : (P x).choice) : Option (Block (P x).wire (L x) d b) :=
  frame (fun x => (P x).U) (fun x => (P x).V) present
    (fun i => (F i).block (N i)) x z

theorem liveFrame_active (i : Active (fun x => (P x).U) present) :
    liveFrame P present F N i.val.1 i.val.2 = some ((F i).block (N i)) := by
  rw [liveFrame,frame,dite_eq_left i.property]

theorem liveFrame_blank (x : X) (z : (P x).choice) (dead : ¬ present ⟨x,z⟩) :
    liveFrame P present F N x z = none := by
  rw [liveFrame,frame,dite_eq_right dead]

variable [∀ x,DecidableEq (L x)]

theorem liveFrame_lines (i : Active (fun x => (P x).U) present) (u : (P i.val.1).wire) :
    Block.lines (liveFrame P present F N i.val.1 i.val.2) u =
      ((F i).A.register.assemble (N i)).line u := by
  rw [liveFrame_active]
  rfl

theorem liveFrame_live (x : X) (z : (P x).choice)
    (h : (∑ u,Block.lines (liveFrame P present F N x z) u) ≠ 0) : present ⟨x,z⟩ := by
  by_contra dead
  simp [liveFrame_blank P present F N x z dead,Block.lines] at h

variable [∀ x,DecidableEq (K x)] [∀ x,CharP (K x) (p x)]

/-- The three block obligations of a weighted terminal contraction. Each
route comparison is required only for an occupied choice. -/
theorem active_panel
    (active : Tests (queryCode (fun x => (P x).U) enc) present)
    (data : Fibre.Generated (activeCode (fun x => (P x).U) present enc)
      (f.pull (origin (fun x => (P x).U) present)) F)
    (ops : f.RingOps false (fun _ => True) enc)
    (labels : ∀ {Y : Type} {code : Y → Word}
      (t : Y → Active (fun x => (P x).U) present)
      (l : ∀ y,(P (t y).val.1).wire),
      Computes code (fun y => activeCode (fun x => (P x).U) present enc (t y)) →
      Tape code (fun y => (P (t y).val.1).V.schema.row) l →
      Register.Decode code (f.pull (fun y => (t y).val.1))
        (fun y => (F (t y)).A.register) (fun y => (F (t y)).A.letters) (fun y => N (t y)) l)
    (positive : 0 < d)
    (tiles : ∀ i : Active (fun x => (P x).U) present,
      ∀ v,Fibre.TerminalComparison (R i) (Ω i.val.1) v)
    (pairs : ∀ i : Active (fun x => (P x).U) present,
      Nonempty (Fibre.PanelPairs (P i.val.1) i.val.2 (tiles i)))
    (value : ∀ x,(P x).choice → K x)
    (exactValue : ∀ i : Active (fun x => (P x).U) present,(R i).value = value i.val.1 i.val.2)
    (deadValue : ∀ x z,¬ present ⟨x,z⟩ → value x z = 0) :
    let B := liveFrame P present F N
    Blocks enc (fun x => (P x).U) (fun x => (P x).V) f B ∧
      (∀ x z,(∑ u,Block.lines (B x z) u) ≠ 0 →
        (Block.clear (B x z) ↔ ∀ t,((P x).batch.trial t).accepts z)) ∧
      ∀ x z,Block.contraction (B x z) = algebraMap (K x) (L x) (value x z) := by
  have toBase : Computes (activeCode (fun x => (P x).U) present enc)
      (fun i => enc i.val.1) := .first _ _
  refine ⟨ofActive (fun x => (P x).U) (fun x => (P x).V) present active
    (data.data (ops.read _ toBase) N labels),?_,?_⟩
  · intro x z live
    have h := liveFrame_live P present F N x z live
    let i : Active (fun x => (P x).U) present := ⟨⟨x,z⟩,h⟩
    obtain ⟨actual⟩ := pairs i
    change Block.clear (liveFrame P present F N i.val.1 i.val.2) ↔ _
    rw [liveFrame_active]
    apply actual.clear positive (F i) (N i)
    rw [← liveFrame_active]
    exact live
  · intro x z
    by_cases h : present ⟨x,z⟩
    · let i : Active (fun x => (P x).U) present := ⟨⟨x,z⟩,h⟩
      change Block.contraction (liveFrame P present F N i.val.1 i.val.2) = _
      rw [liveFrame_active]
      exact ((F i).result (N i)).trans (congrArg (algebraMap (K x) (L x)) (exactValue i))
    · rw [liveFrame_blank P present F N x z h,deadValue x z h,map_zero]
      rfl

end Holant.Oracle.Blocks
