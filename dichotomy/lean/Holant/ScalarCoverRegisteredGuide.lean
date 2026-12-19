import Holant.ScalarCoverRegisteredTrace
import Holant.ScalarCoverRegisteredOrder
import Holant.ScalarCoverIntegralRows

/-! Assemble the registered trace test from the local bond witnesses of
an actual formal guide route. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin n)
  {k : Type} [Field k] (ν : Descent.Place k) (table : IntegralRetainedTable ν x)
  {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
  (spin : ∀ e, B.numberedRetainedCarrier edge x (B.orderedRetainedNumber edge x formal) e ↪ A₀)

theorem registered_guide_trace (shape : RetainedSource (T:=T) ν table)
    {p : Oracle.Tour.Path n} (proper : p.Proper)
    (site : Fin (p.steps+1) → Ω × V) (left right : ∀ i, W.Positions (site i).2)
    (bond : ∀ i, (T (site i)).ready.Bond (left i) (right i))
    (enter : ∀ i, B.coverFormalEnd edge formal ⟨site i,left i⟩ = p.position i)
    (exit : ∀ i, Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,right i⟩) =
      p.position (finRotate _ i)) (first : left 0 ∈ retained x (site 0))
    {Y : Type} [Fintype Y] (U : Fin (p.steps+1) → Matrix Y A₀ k) (V₀ : Fin (p.steps+1) → Matrix A₀ Y k)
    (entry : Fin (p.steps+1) → Matrix Y Y k)
    (read : ∀ i (q : CoverRetainedPair x T) (b : Bool),
      B.coverFormalEnd edge formal ⟨q.1,(retainedPairPort x T q b).val⟩ = p.position i →
      Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨q.1,(retainedPairPort x T q (!b)).val⟩) =
        p.position (finRotate _ i) →
      ∀ base : RetainedPairWord q, ν.reduce (table q.1 base) ≠ 0 →
        let M := B.paddedRetainedMatrix edge x h hal T (B.orderedRetainedNumber edge x formal) ν table spin q base b
        V₀ i * U i * M = M ∧ ∃ c : k, c ≠ 0 ∧ entry i = c • (U i * M * V₀ (finRotate _ i)))
    (support : (∑ y : B.KeptWord edge x,
      ∏ u : Ω × V, ν.reduce (table u (B.keptRow edge x h hal y u))) ≠ 0) :
    (List.ofFn entry).prod.trace ≠ 0 := by
  let idx := B.orderedRetainedNumber edge x formal
  let e := B.orderedRetainedEmbed edge x formal
  have kept := B.retained_through_visits edge x h hal T formal p site left right bond enter exit first
  obtain ⟨pair,side,he,hf⟩ := B.orderedRetainedVisits_of_bonds edge x h hal T formal p
    (fun i => ⟨site i,left i,right i,bond i,kept i,enter i,exit i⟩)
  have hsupp : (∑ y : ∀ i, B.numberedRetainedCarrier edge x idx i,
    ∏ u : Ω × V,B.numberedRetainedRow edge x h hal idx ν table u
      (fun i => y (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1)) ≠ 0 :=
    (B.numberedRetainedValue_eq edge x h hal idx ν table).symm.trans_ne support
  obtain ⟨base,live⟩ := B.retainedBases_of_support edge x h hal T idx ν table hsupp
  have witnessed (i : Fin (p.steps+1)) := read i (pair i) (side i)
    ((B.orderedRetainedEnd edge x h hal T formal (pair i) (side i)).symm.trans (he i))
    (by
      have q := B.orderedRetainedEnd edge x h hal T formal (pair i) (!(side i))
      have g := hf i
      dsimp only at g q
      rw [End.onWires_flip,q] at g
      exact g)
    (base (pair i)) (live (pair i))
  exact B.physical_registered_trace_framed edge x h hal T idx ν table spin shape e proper pair side
    (fun i => base (pair i)) (fun i => live (pair i)) he hf U V₀ entry
    (fun i => (witnessed i).1) (fun i => (witnessed i).2) hsupp

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq D] in
theorem IntegralRows.retainedSource {L : Set ℂ} {book : ∀ v, Book F f L v}
    (rows : IntegralRows ν book x T) : RetainedSource (T:=T) ν rows.reg := by
  intro u
  obtain ⟨c,hc,e⟩ := rows.reg_source u
  exact ⟨c,hc,congrFun e⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
