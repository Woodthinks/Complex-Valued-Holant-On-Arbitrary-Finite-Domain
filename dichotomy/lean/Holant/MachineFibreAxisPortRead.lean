import Holant.MachineFibreAxisTipApply
import Holant.MachineFibreAxisTipName

/-! The square coefficient of a visit and its rectangular wire form represent the same padded matrix. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)



open Oracle.Tour Oracle.Transfer Oracle.Transfer.RegisteredCycle Oracle.Chart.Transfer
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition Channel.Filtration.Link

variable {k : Type} [Field k] (ν : Descent.Place k) {n : ℕ}
  (frame : ∀ e,AxisFrame D (B.axisCarrier x e) k)
  (project : End n → Matrix (D × D) (D × D) k)
  (entry : End n → End n → MapOn (D × D) k)

local notation "wire" => (fun z : AxisEnds (W:=W) (Ω:=Ω) => (B.axisPin edge z).1)
local notation "spin" => (B.axisSpin x)
local notation "port" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)))
local notation "source₀" => (fun (q : CoverRetainedPair x T) (b : Bool) =>
  padPair (B.rowSpin edge x h q.1 (retainedPairPort x T q b).val)
    (B.rowSpin edge x h q.1 (retainedPairPort x T q (!b)).val)
    (directedRetainedPair x T q b))


omit [DecidableEq D] in
set_option maxHeartbeats 11000 in
theorem retained_tip_read (q : CoverRetainedPair x T) (c : Bool) {Y Z : Type}
    (l : Y ≃ RetainedPairCarrier q c) (r : Y ≃ RetainedPairCarrier q (!c))
    (M : Matrix Y Y k) (i : RetainedPairCarrier q c ↪ Z) (j : RetainedPairCarrier q (!c) ↪ Z)
    (reads : PairReading (F:=F) x ν q.1 (retainedPairPort x T q c).val
      (retainedPairPort x T q (!c)).val l r M) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (padPair i j (directedRetainedPair x T q c))
      (padPair (l.toEmbedding.trans i) (r.toEmbedding.trans j) M) := by
  exact coverBlock_read_table (A:=A) (F:=F) (W:=W) (Ω:=Ω) (f:=f) (Y:=Y) (Z:=Z)
    x ν q.1 (T q.1) q.2.val (fun b => (retainedPairPort x T q b).val) (retained_pair_tips x T q)
    (physicalRetainedPair q) (retained_pair_physical x T q) (directedRetainedPair x T q)
    (retained_pair_forward x T q) (retained_pair_reverse x T q) c l r M i j reads
    (retainedPairPort x T q c).property (retainedPairPort x T q (!c)).property

set_option maxHeartbeats 15000 in
theorem portReading_self (q : CoverRetainedPair x T) (c : Bool) :
    B.PortReading edge x h T ν q c q.1
      (retainedPairPort x T q c).val (retainedPairPort x T q (!c)).val := by
  intro Y l r M reads
  exact retained_tip_read x T ν q c l r M
    (B.rowSpin edge x h q.1 (retainedPairPort x T q c).val)
    (B.rowSpin edge x h q.1 (retainedPairPort x T q (!c)).val) reads

end Holant.Pauli.Sites.Selection.Plan.Viewed
