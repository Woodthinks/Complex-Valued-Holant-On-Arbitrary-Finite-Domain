import Holant.MachineFibreAxisSource
import Holant.MachineFibreAxisCycle

/-! A registered step carries its matrix on the common physical alphabet of the wire. The integral reading is stated in both directions of a retained pair. -/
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

def AxisVisit (u v : AxisEnds (W:=W) (Ω:=Ω)) (a b : End n) : Prop :=
  ∃ M : Matrix (B.axisCarrier x (wire u)) (B.axisCarrier x (wire v)) k,
    ((frame (wire u)).directed a.2).Step ((frame (wire v)).directed b.2)
      (project a) (project b) (entry a b) M ∧
    ∀ q c,port q c = u → port q (!c) = v →
      Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (source₀ q c) (padPair (spin (wire u)) (spin (wire v)) M)

omit [DecidableEq D] [Nonempty D] in
theorem step_padded_ne_zero {J L R : Type} [Fintype J] [Fintype L] [Nonempty J]
    {u : AxisFrame D J k} {v : AxisFrame D L k} {P Q : Matrix (D × D) (D × D) k}
    {T₀ : MapOn (D × D) k} {M : Matrix J L k} (step : u.Step v P Q T₀ M)
    (a : J ↪ R) (b : L ↪ R) : padPair a b M ≠ 0 := by
  obtain ⟨_,_,N,_,_,_,_,_,mn,_,_⟩ := step
  intro dead
  have zero : M = 0 := by
    ext i j
    exact (padPair_at a b M i j).symm.trans (congrFun (congrFun dead (a i)) (b j))
  rw [zero,Matrix.zero_mul] at mn
  exact zero_ne_one mn

end Holant.Pauli.Sites.Selection.Plan.Viewed
