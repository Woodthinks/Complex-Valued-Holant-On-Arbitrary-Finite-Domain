import Holant.MachineTerminalJointPull
import Holant.MachineFibreJointDegree
import Holant.MachineFibreTerminalQuery
import Holant.MachineFibrePhysicalBounds

/-! Reuse the recovered joint frame on every actual physical-choice
query and read its formal slot dimensions from the input wire book. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {enc : X → Word} {S : X → Data D} {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K}
  {d a w : ℕ} [NeZero d] [NeZero a]
  (P : ∀ h : HeadRequest S,Fin d → Matrix D D (K h.1)) (bound : d ≤ w)
  {Q : ∀ h : HeadRequest S,Fin d → Fin a → Matrix (D × D) (D × D) (K h.1)}
  (A : JointFrame.Aligned a ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)

local notation "Query" => Queries P bound
local notation "src" => choiceCode (enc := enc) P bound
local notation "origin" => (Sigma.fst : Query → X)
local notation "state" => (fun q : Query => S (Sigma.fst q))

def choiceHead (h : HeadRequest state) : HeadRequest S := ⟨h.1.1,h.2⟩

omit [Nonempty D] [NeZero d] in
theorem choiceHead_read : Computes ((wireIndex state).inspect src)
    (fun h => (wireIndex S).inspect enc (choiceHead P bound h)) := by
  have base : Computes src (fun q : Query => enc q.1) := .first _ _
  exact (wireIndex S).call (base.read Sigma.fst (wireIndex state).origin) (wireIndex state).element

def choiceAlignment : JointFrame.Aligned a ((wireIndex state).inspect src)
    ((e.pull origin).pull Sigma.fst) (fun h => P (choiceHead P bound h))
      (fun h => Q (choiceHead P bound h)) :=
  A.pull (choiceHead P bound) (choiceHead_read P bound)

def choiceDegree (q : Query) (i : Fin ((S q.1).formalSize a)) : ℕ :=
  formalJointDegree (S := state) (e := e.pull origin) (enc := src)
    (P := fun h => P (choiceHead P bound h)) (Q := fun h => Q (choiceHead P bound h))
    (choiceAlignment P bound A) (chosen P bound)
    (chosen_live P bound) q i

omit [Nonempty D] [NeZero d] [NeZero a] in
theorem choiceDegree_le (q : Query) (i : Fin ((S q.1).formalSize a)) :
    choiceDegree P bound A q i ≤ a :=
  formalJointDegree_le (S := state) (e := e.pull origin) (enc := src)
    (P := fun h => P (choiceHead P bound h)) (Q := fun h => Q (choiceHead P bound h))
    (choiceAlignment P bound A) (chosen P bound) (chosen_live P bound) q i

omit [Nonempty D] in
theorem choiceDegree_read (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
    (entries : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun h => P h j))
    {Y : Type} {code : Y → Word} (r : Y → Query)
    (i : ∀ y,Fin ((S (r y).1).formalSize a))
    (hr : Computes code (fun y => src (r y))) (hi : Counts code (fun y => (i y).val)) :
    Counts code (fun y => choiceDegree P bound A (r y) (i y)) := by
  have base : Computes src (fun q : Query => enc q.1) := .first _ _
  let input := data.read origin base
  have labels := chosen_row P bound data ops entries
  exact input.read_formalJointDegree (S := state) (e := e.pull origin) (enc := src)
    (P := fun h => P (choiceHead P bound h)) (Q := fun h => Q (choiceHead P bound h))
    (choiceAlignment P bound A) (chosen P bound)
    (chosen_live P bound) labels r i hr hi

omit [Nonempty D] [NeZero d] [NeZero a] in
/-- The same slot bound and the input arity bound control every compact
solver fibre for a physical choice. -/
theorem choiceLayout_bounded
    (layout : ∀ q : Query,BondLayout (S q.1) a)
    (degree : ∀ q i,(layout q).degree i = choiceDegree P bound A q i)
    {labels : ∀ q : Query,Fin (layout q).layout.regBook.entries.length → Type}
    [∀ q i,Fintype (labels q i)]
    (packet : ∀ q i,labels q i → Oracle.Chart.Relay.Label (Fin ((layout q).layout.regDegree i)) (K q.1))
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) (q : Query) :
    ((layout q).layout.skeleton (K q.1) (labels q) (packet q)).Bounded a (m * a) := by
  apply (layout q).layout.skeleton_bounded (packet q)
  · intro i
    change (layout q).degree i ≤ _
    rw [degree q i]
    exact choiceDegree_le P bound A q i
  · exact arity q.1

end Holant.Channel.Filtration.Data.TerminalAlphabet
