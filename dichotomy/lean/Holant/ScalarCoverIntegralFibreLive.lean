import Holant.ScalarCoverIntegralFibreAt
import Holant.ScalarCoverRegisteredNumbering
import Holant.MachineRegisteredFibreSupport

/-! Integral cover rows yield live numbered solver fibres. The register
tests and the pure pair tables give the solver its local factors. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

/-- A reweighted matrix family retains every entry which survives reduction. -/
abbrev PreservesPureSupport {P k : Type} [Field k] {A B : P → Type}
    (ν : Descent.Place k) (N : ∀ p,Matrix (A p) (B p) ν.A) (M : ∀ p,Matrix (A p) (B p) k) : Prop :=
  ∀ p i j,ν.reduce (N p i j) ≠ 0 → M p i j ≠ 0

theorem preservesPureSupport_reduction {P k : Type} [Field k] {A B : P → Type}
    (ν : Descent.Place k) (N : ∀ p,Matrix (A p) (B p) ν.A) :
    PreservesPureSupport ν N (fun p => (N p).map ν.reduce) :=
  fun _ _ _ live => live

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

set_option maxHeartbeats 1250000 in
shared_theorem reducedSolverFibre_active (M : ∀ p : CoverPair x T, ResiduePair (K:=k) x T p)
    (keep : PreservesPureSupport ν a.val.pure M) :=
  apply_raw% (@TypedFibre.fibre_active k)
    (B.typedFibre edge x h hal T Q (fun u y => ν.reduce (a.reg u y)) M)
    (inferInstance : Field k)
    (apply_raw% (B.localFibre_active edge x h hal T ν book a) M keep)

end Holant.Pauli.Sites.Selection.Plan.Viewed
