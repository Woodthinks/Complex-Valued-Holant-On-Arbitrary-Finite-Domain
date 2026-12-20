import Holant.ScalarCoverNativeLine
import Holant.ScalarCoverPointRegister

/-! Every retained incidence gives a reachable marked head in the
phase-adjusted scan. Its measured packet is a numbered reindexing of
the local one, with transpose on the reverse side. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  {book : NormalBook n} {edge : Fin G.edges → Equiv.Perm Unit}
  {q : ∀ e,n.scan.Selection.J (headAt (Many.ends G) e)}
  (s : book.NativeSector edge q)


open Channel.Filtration.ReplayOp Oracle.Chart.Weyl
open Pauli.Sites.Selection.Plan.Viewed.Book

variable (u : Unit × Fin G.vertices)
local notation "W" => n.scan.Selection
local notation "a₀" => (s.occupation u.1 u.2)
local notation "keep₀" => (retained s.occupation u)
local notation "slot₀" => (fun i : (keep₀) => (W).Row u.2 (a₀).val i.val)

local notation "B" => n.placement.viewed
local notation "avail₀" => ((n.scan.flat book.original).available)
local notation "pin" => (Many.ends G)
local notation "phase₀" => (n.scan.r.updated n.scan.adjusted n.phase)
variable (i : (retained s.occupation u))
local notation "kept₀" => ((B).keptWireAt edge s.occupation s.compatible n.restart.aligned u i)
local notation "side₀" => ((pin) ⟨u.2,i.val.1⟩).2
local notation "head₀" => (headAt (pin) ((pin) ⟨u.2,i.val.1⟩).1)
local notation "rename₀" => ((B).rename ⟨u.2,i.val.1⟩)
local notation "axis₀" => ((rename₀).axis i.val.2)
local notation "raw₀" => ((B).axisHeadPoint s.occupation (kept₀).val)

theorem nativeHead_at (head : (W).Point) (eq : head = (raw₀))
    (p : (slot₀) i ≃ SpaceAt head) (hp : ∀ z,HEq (p z) z) :
    (W).hit (phase₀) head ∧
      ∃ (marked : (W).witnessed head)
        (e : Fin (n.placement.packet head marked).n ≃ s.nativeTag u i),∀ t,
        Along n.place (n.placement.rowRegister head marked t)
          (reframe p.symm (fun j => orientLabel (side₀) (s.nativeLine u i j)) (e t)) := by
  subst head
  have marked := n.placement.coverHeadWitness edge s.occupation s.compatible (avail₀) (kept₀)
  have here : (W).witnessed ((W).point u.2 (a₀).val i.val) :=
    ((W).keep_iff u.2 (a₀).val i.val).mp
      ((W).contains _ n.restart.valid (avail₀) u.2 (a₀).val i.property)
  refine ⟨book.scaled.hit.mpr ?_,marked,?_⟩
  · rw [← (B).axisHeadPoint_eq edge s.occupation s.compatible (kept₀).val]
    exact (kept₀).property
  · exact n.placement.headRow_along here marked (side₀)
      ((B).kept_axis_incidence edge s.occupation s.compatible n.restart.aligned u i)
      p hp (s.nativeLine u i) (s.nativeLine_along u i)

variable (tag : (n.scan.Selection).J (headAt (Many.ends G) ((Many.ends G) ⟨u.2,i.val.1⟩).1))
local notation "point₀" => (⟨(head₀),tag,(axis₀)⟩ : (W).Point)

theorem nativeHead_eq (same : tag = (rename₀).block ((a₀).val i.val.1)) :
    (point₀) = (raw₀) :=
  Sigma.ext rfl (Eq.heq (Prod.ext
    (same.trans ((B).coverBlock edge s.occupation s.compatible u i.val.1)) rfl))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
