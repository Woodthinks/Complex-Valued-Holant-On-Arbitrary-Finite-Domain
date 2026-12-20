import Holant.MachineFibreAxisVisit

/-! The support of the register load forces a nonzero return for every retained closed word in the joint alphabet. -/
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
theorem registered_native_guide
    (native : Fin (p.steps+1) → Matrix (B.AxisSpace x) (B.AxisSpace x) k)
    (live : ∀ i,native i ≠ 0)
    (read : ∀ i q b, port q b = ⟨site i,left i⟩ → port q (!b) = ⟨site i,right i⟩ →
      Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (source₀ q b) (native i)) :
    (List.ofFn native).prod.trace ≠ 0 := by
  let idx := B.orderedRetainedNumber edge x formal
  let unit (_ : Fin (p.steps+1)) := (1 : Matrix (B.AxisSpace x) (B.AxisSpace x) k)
  have see (i : Fin (p.steps+1)) (q : CoverRetainedPair x T) (b : Bool)
      (s : port q b = ⟨site i,left i⟩) (t : port q (!b) = ⟨site i,right i⟩) :
      Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
        (B.paddedRetainedSource edge x h hal T idx (B.keptSpin edge x idx) q b) (native i) := by
    rw [B.padded_axis_source edge x h hal T idx]
    exact read i q b s t
  have result := B.registered_guide_trace_of_native_reads edge x h hal T ν table formal
    (B.keptSpin edge x idx) shape proper site left right bond enter exit first
    unit unit native live (fun i => by simp only [unit,Matrix.one_mul]) see support
  simp only [unit,Matrix.one_mul,Matrix.mul_one] at result
  have dec : (fun a b : B.AxisSpace x => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (B.AxisSpace x)) := Subsingleton.elim _ _
  rw [dec] at result
  exact result

end Holant.Pauli.Sites.Selection.Plan.Viewed
