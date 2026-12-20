import Holant.MachineFibreAxisRegister
import Holant.ScalarCoverRegisteredGuide

/-! Select the two incident ports along a registered cycle before instantiating
the ambient graph with a terminal sector. -/

set_option autoImplicit false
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

open Oracle.Tour Oracle.Transfer Oracle.Transfer.RegisteredCycle Oracle.Chart.Transfer
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition Channel.Filtration.Link

variable {k : Type} [Field k] (ν : Descent.Place k) {n : ℕ}
  (frame : ∀ e,AxisFrame D (B.axisCarrier x e) k)
  (project : End n → Matrix (D × D) (D × D) k)
  (entry : End n → End n → MapOn (D × D) k)
  [Fintype Ω] [DecidableEq Ω]

theorem registered_axis_of_visits {L : Set ℂ} {book : ∀ v, Book F f L v}
    (rows : IntegralRows ν book x T)
    (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin n)
    {p : Oracle.Tour.Path n} (proper : p.Proper) (site : Fin (p.steps+1) → Ω × V)
    (support : (∑ y : B.KeptWord edge x,
      ∏ u : Ω × V, ν.reduce (rows.reg u (B.keptRow edge x h hal y u))) ≠ 0)
    (links : ∀ i, ∃ a b : W.Positions (site i).2,
      (T (site i)).ready.Bond a b ∧
      B.coverFormalEnd edge formal ⟨site i,a⟩ = p.position i ∧
      Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,b⟩) = p.position (finRotate _ i) ∧
      B.AxisVisit edge x h T ν frame project entry ⟨site i,a⟩ ⟨site i,b⟩
        (p.position i) (p.position (finRotate _ i)))
    (kept : ∀ a : W.Positions (site 0).2,
      B.coverFormalEnd edge formal ⟨site 0,a⟩ = p.position 0 → a ∈ retained x (site 0)) :
    partialTrace (regroupMap (Y (project (p.position 0)) *
      (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod)) ≠ 0 := by
  choose a b step using links
  exact B.registered_axis_cycle edge x h hal T ν frame project entry rows.reg formal
    (IntegralRows.retainedSource x T ν rows) proper site a b
    (fun i => (step i).1) (fun i => (step i).2.1) (fun i => (step i).2.2.1)
    (kept (a 0) (step 0).2.1) support (fun i => (step i).2.2.2)

end Holant.Pauli.Sites.Selection.Plan.Viewed
