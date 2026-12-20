import Holant.ScalarCoverFibreRegisterLoad


/-! Identify the retained contraction with the support of a solver load. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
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
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

variable {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) k)
  (a : IntegralRows ν book x T)

section Solver
open Quadratic.Mixed Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

set_option maxHeartbeats 185000 in
/-- The solver tests the same retained contraction used by the physical
visit trace. A live anchor contributes a nonzero scalar at each site. -/
theorem reducedSolverFibre_load_support (M : ∀ p : CoverPair x T, ResiduePair (K:=k) x T p)
    (z : (B.reducedSolverFibre edge x h hal T ν book Q a M).Marks)
    (live : (B.reducedSolverFibre edge x h hal T ν book Q a M).valid z) :
    ((B.reducedSolverFibre edge x h hal T ν book Q a M).load z).value ≠ 0 ↔
      (∑ y : B.KeptWord edge x, ∏ u : Ω × V, ν.reduce (a.reg u (B.keptRow edge x h hal y u))) ≠ 0 :=
  B.solverFibre_load_support edge x h hal T Q (fun u r => ν.reduce (a.reg u r)) M z live

end Solver

end Holant.Pauli.Sites.Selection.Plan.Viewed
