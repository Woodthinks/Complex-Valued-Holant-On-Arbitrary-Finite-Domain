import Holant.ScalarCoverRegisteredNumbering
import Holant.MachineRegisteredActualTrace
import Holant.MachineRegisteredPaddedCut
import Holant.MachineRouteCarrierTrace

/-! A candidate told to visit actual retained physical pairs sees a
nonzero trace on the support of the stored registered contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Oracle.Transfer Oracle.Transfer.RegisteredCycle
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  {k : Type} [Field k] (ν : Descent.Place k)
  (table : IntegralRetainedTable ν x) {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
  (spin : ∀ e, B.numberedRetainedCarrier edge x idx e ↪ A₀)

def paddedRetainedMatrix (p : CoverRetainedPair x T) (base : RetainedPairWord p) (b : Bool) : Matrix A₀ A₀ k :=
  let wire := B.numberedRetainedEnds edge x h hal idx
  padPair (spin (wire ⟨p.1,orientedRetainedPort x T p b false⟩).1)
    (spin (wire ⟨p.1,orientedRetainedPort x T p b true⟩).1)
    (B.numberedRetainedMatrix edge x h hal T idx ν table p base b)

theorem physical_registered_trace (shape : RetainedSource (T:=T) ν table) {n : ℕ} (embed : Fin m ↪o Fin n) {p₀ : Oracle.Tour.Path n}
    (proper : p₀.Proper) (pair : Fin (p₀.steps+1) → CoverRetainedPair x T) (side : Fin (p₀.steps+1) → Bool)
    (base : ∀ i, RetainedPairWord (pair i)) (baseLive : ∀ i, ν.reduce (table (pair i).1 (base i)) ≠ 0)
    (enter : ∀ i, End.onWires embed (B.numberedRetainedPairs edge x h hal T idx (.inr (pair i,side i))) = p₀.position i)
    (exit : ∀ i, End.onWires embed (Oracle.Tour.Pairing.flip
      (B.numberedRetainedPairs edge x h hal T idx (.inr (pair i,!(side i))))) = p₀.position (finRotate _ i))
    (entry : Fin (p₀.steps+1) → Matrix A₀ A₀ k)
    (observed : ∀ i, ∃ c : k, c ≠ 0 ∧ entry i =
      c • B.paddedRetainedMatrix edge x h hal T idx ν table spin (pair i) (base i) (side i))
    (support : (∑ y : ∀ e, B.numberedRetainedCarrier edge x idx e,
      ∏ u : Ω × V, B.numberedRetainedRow edge x h hal idx ν table u
        (fun i => y (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1)) ≠ 0) :
    (List.ofFn entry).prod.trace ≠ 0 := by
  let wire := B.numberedRetainedEnds edge x h hal idx
  let reg := B.numberedRetainedRow edge x h hal idx ν table
  let row := padded wire spin reg
  let ends := B.numberedRetainedPairs edge x h hal T idx
  let M i := B.paddedRetainedMatrix edge x h hal T idx ν table spin (pair i) (base i) (side i)
  have fit (q : CoverRetainedPair x T) (b : Bool) :
      wire ⟨q.1,retainedPairPort x T q b⟩ = ends (.inr (q,b)) := rfl
  have hrow : (∑ y : Fin m → A₀,∏ u : Ω × V, row u (fun i => y (wire ⟨u,i⟩).1)) ≠ 0 :=
    (padded_contraction wire spin reg).trans_ne support
  apply (trace_of_projective_steps M entry observed).mpr
  refine actual_trace_onWires wire ends (fun q => q.1) (retainedPairPort x T) fit row embed proper pair side
    enter exit M (fun i => ?_) (fun i => ?_) hrow
  · intro a b same
    exact padded_cut wire spin reg (pair i).1 (orientedRetainedPort x T (pair i) (side i))
      (B.numberedRetainedMatrix edge x h hal T idx ν table (pair i) (base i) (side i))
      (B.numberedRetainedMatrix_cut edge x h hal T idx ν table shape (pair i) (base i) (baseLive i) (side i)) a b same
  · obtain ⟨a,b,h⟩ := B.numberedRetainedMatrix_live edge x h hal T idx ν table (pair i) (base i) (baseLive i) (side i)
    let e := spin (wire ⟨(pair i).1,orientedRetainedPort x T (pair i) (side i) false⟩).1
    let f := spin (wire ⟨(pair i).1,orientedRetainedPort x T (pair i) (side i) true⟩).1
    exact ⟨e a,f b,(padPair_at e f _ a b).trans_ne h⟩

theorem physical_registered_trace_framed (shape : RetainedSource (T:=T) ν table) {n : ℕ} (embed : Fin m ↪o Fin n) {p₀ : Oracle.Tour.Path n}
    (proper : p₀.Proper) (pair : Fin (p₀.steps+1) → CoverRetainedPair x T) (side : Fin (p₀.steps+1) → Bool)
    (base : ∀ i, RetainedPairWord (pair i)) (baseLive : ∀ i, ν.reduce (table (pair i).1 (base i)) ≠ 0)
    (enter : ∀ i, End.onWires embed (B.numberedRetainedPairs edge x h hal T idx (.inr (pair i,side i))) = p₀.position i)
    (exit : ∀ i, End.onWires embed (Oracle.Tour.Pairing.flip
      (B.numberedRetainedPairs edge x h hal T idx (.inr (pair i,!(side i))))) = p₀.position (finRotate _ i))
    {Y : Type} [Fintype Y] (U : Fin (p₀.steps+1) → Matrix Y A₀ k) (V₀ : Fin (p₀.steps+1) → Matrix A₀ Y k)
    (entry : Fin (p₀.steps+1) → Matrix Y Y k)
    (frame : ∀ i, let M := B.paddedRetainedMatrix edge x h hal T idx ν table spin (pair i) (base i) (side i)
      V₀ i * U i * M = M)
    (observed : ∀ i, ∃ c : k, c ≠ 0 ∧ entry i = c •
      (U i * B.paddedRetainedMatrix edge x h hal T idx ν table spin (pair i) (base i) (side i) * V₀ (finRotate _ i)))
    (support : (∑ y : ∀ e, B.numberedRetainedCarrier edge x idx e,
      ∏ u : Ω × V, B.numberedRetainedRow edge x h hal idx ν table u
        (fun i => y (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1)) ≠ 0) :
    (List.ofFn entry).prod.trace ≠ 0 := by
  let M i := B.paddedRetainedMatrix edge x h hal T idx ν table spin (pair i) (base i) (side i)
  apply (projective_framed_cycle_nonzero M U V₀ entry frame observed).mpr
  exact B.physical_registered_trace edge x h hal T idx ν table spin shape embed proper pair side base baseLive enter exit M
    (fun i => ⟨1,one_ne_zero,(one_smul k (M i)).symm⟩) support

end Holant.Pauli.Sites.Selection.Plan.Viewed
