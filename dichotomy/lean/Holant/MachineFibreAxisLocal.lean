import Holant.MachineFibreAxisLift

/-! The local square reading is sufficient to certify a full axis visit. Only retained ports request an integral source comparison. -/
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

theorem axisVisit_of_local (u : Ω × V) (a b : W.Positions u.2)
    (s t : End n) {Y : Type}
    (l : Y ≃ W.Row u.2 (x u.1 u.2).val a) (r : Y ≃ W.Row u.2 (x u.1 u.2).val b)
    (M : Matrix Y Y k) (reads : PairReading (F:=F) x ν u a b l r M)
    (step : ((frame (wire ⟨u,a⟩)).directed s.2).Step ((frame (wire ⟨u,b⟩)).directed t.2)
      (project s) (project t) (entry s t)
      (M.submatrix (l.trans (B.axisRead edge x h u a)).symm
        (r.trans (B.axisRead edge x h u b)).symm)) :
    B.AxisVisit edge x h T ν frame project entry ⟨u,a⟩ ⟨u,b⟩ s t := by
  refine ⟨_,step,?_⟩
  intro q c hs ht
  rw [padPair_move]
  exact B.pairReading_pad edge x h T ν u a b l r M reads q c hs ht

end Holant.Pauli.Sites.Selection.Plan.Viewed
