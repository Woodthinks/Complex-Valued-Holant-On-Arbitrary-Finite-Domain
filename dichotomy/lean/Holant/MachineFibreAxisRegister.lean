import Holant.MachineFibreAxisWord

/-! The incoming and outgoing retained carriers are literally the same physical wire. Equality of these wire indices transports every local bridge before taking the trace. -/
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
variable [Fintype Ω] [DecidableEq Ω] (table : IntegralRetainedTable ν x)
  (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin n)
  (shape : RetainedSource (T:=T) ν table)
  {p : Oracle.Tour.Path n} (proper : p.Proper)
  (site : Fin (p.steps+1) → Ω × V) (left right : ∀ i, W.Positions (site i).2)
  (bond : ∀ i, (T (site i)).ready.Bond (left i) (right i))
  (enter : ∀ i, B.coverFormalEnd edge formal ⟨site i,left i⟩ = p.position i)
  (exit : ∀ i, Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,right i⟩) =
    p.position (finRotate _ i))
  (first : left 0 ∈ retained x (site 0))
  (support : (∑ y : B.KeptWord edge x,
    ∏ u : Ω × V, ν.reduce (table u (B.keptRow edge x h hal y u))) ≠ 0)

include shape proper bond enter exit first support in
theorem registered_axis_cycle
    (move : ∀ i,B.AxisVisit edge x h T ν frame project entry ⟨site i,left i⟩ ⟨site i,right i⟩
      (p.position i) (p.position (finRotate _ i))) :
    partialTrace (regroupMap (Y (project (p.position 0)) *
      (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod)) ≠ 0 := by
  let a (i : Fin (p.steps+1)) := wire ⟨site i,left i⟩
  let b (i : Fin (p.steps+1)) := wire ⟨site i,right i⟩
  let next := finRotate (p.steps+1)
  have wireEq : b = fun i => a (next i) := by
    funext i
    exact formal.injective (congrArg Prod.fst ((exit i).trans (enter (next i)).symm))
  have rows : ∀ i,∃ M : Matrix (B.axisCarrier x (a i)) (B.axisCarrier x (b i)) k,
      ((frame (a i)).directed (p.position i).2).Step ((frame (b i)).directed (p.position (next i)).2)
        (project (p.position i)) (project (p.position (next i))) (entry (p.position i) (p.position (next i))) M ∧
      ∀ q c,port q c = ⟨site i,left i⟩ → port q (!c) = ⟨site i,right i⟩ →
        Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (source₀ q c)
          (padPair (spin (a i)) (spin (b i)) M) := move
  rw [wireEq] at rows
  choose M step read using rows
  let native (i : Fin (p.steps+1)) := padPair (spin (a i)) (spin (a (next i))) (M i)
  have live (i : Fin (p.steps+1)) : native i ≠ 0 :=
    step_padded_ne_zero (step i) _ _
  have nonzero := B.registered_native_guide edge x h hal T ν table formal
    shape proper site left right bond enter exit first support native live read
  have result := AxisFrame.registered_cycle (fun i => (frame (a i)).directed (p.position i).2)
    (fun i => project (p.position i)) (fun i => entry (p.position i) (p.position (next i)))
    M (fun i => spin (a i)) step nonzero
  have dec : (fun a b : D => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq D) :=
    Subsingleton.elim _ _
  rw [dec] at result
  exact result

end Holant.Pauli.Sites.Selection.Plan.Viewed
