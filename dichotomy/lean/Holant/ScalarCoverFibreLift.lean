import Holant.ScalarCoverFibreMap
import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverFibrePhaseFree
import Holant.ScalarCoverIntegralFibreData

/-! The solver fibre of a compatible cover is the residue of the same
integral contraction whose complex realization is the phase-free cover
value. Packet labels control the solver's tests and do not enter the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart Quadratic.Mixed.WeylNetwork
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
  {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) k)
  (rows : IntegralRows ν book x T)

private theorem same_integral_value {K : Type} [Field K] (place : Descent.Place K)
    {v : place.A} {l t c : ℂ} {r y : K}
    (left : l = place.A.subtype v) (right : r = place.reduce v)
    (rows : l = c) (axes : t = c) (labels : r = y) :
    ∃ z : place.A, place.A.subtype z = t ∧ place.reduce z = y :=
  ⟨v, left.symm.trans (rows.trans axes.symm), right.symm.trans labels⟩

theorem solverFibre_specializes_with_completion (B' : P.Viewed)
    (hU : ∀ e, B'.U (pin.symm (e,true)) = (B'.U (pin.symm (e,false)))ᴴᵀ) :
    ∃ z : ν.A, ν.A.subtype z =
        trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) ∧
      ν.reduce z = (B.integralSolverFibre edge x h hal T ν book Q rows).value := by
  let Z (e : B.KeptWire edge x) (_ : Γ e) : Relay.Label (B.axisCarrier x e.val) ν.A := 0
  let Zs (e : B.KeptWire edge x) (j : Γ e) := (Z e j).map ν.A.subtype
  let Zr (e : B.KeptWire edge x) (j : Γ e) := (Z e j).map ν.reduce
  have left := (apply_raw% (B.solverFibre_map_value edge x h hal T (K:=↥ν.A) (Γ:=Γ))
    Z rows.val.reg rows.val.pure (inferInstance : CommSemiring ν.A)
    ℂ (inferInstance : Field ℂ) ν.A.subtype)
  have right := (apply_raw% (B.solverFibre_map_value edge x h hal T (K:=↥ν.A) (Γ:=Γ))
    Z rows.val.reg rows.val.pure (inferInstance : CommSemiring ν.A)
    k (inferInstance : Field k) ν.reduce)
  have read := (apply_raw% (B.solverFibre_full_rows edge x h hal T (K:=ℂ) (Γ:=Γ))
    Zs (fun (u : Ω × V) => ν.A.subtype ∘ rows.val.reg u)
    (fun (p : CoverPair x T) => (rows.val.pure p).map ν.A.subtype) (inferInstance : Field ℂ)
    (fun (u : Ω × V) => (book u.2).g (x u.1 u.2)) rows.property.2)
  have labels := (apply_raw% (B.solverFibre_value_labels edge x h hal T (K:=k) (Γ:=Γ))
    Zr (fun (u : Ω × V) => ν.reduce ∘ rows.val.reg u)
    (fun (p : CoverPair x T) => (rows.val.pure p).map ν.reduce) (inferInstance : Field k) Q)
  kernel_exact (same_integral_value ν left right read
    (B.cover_phaseFree_axes_of_paired_view edge x h book B' hU) labels)

theorem solverFibre_specializes
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ) :
    ∃ z : ν.A, ν.A.subtype z =
        trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) ∧
      ν.reduce z = (B.integralSolverFibre edge x h hal T ν book Q rows).value :=
  B.solverFibre_specializes_with_completion edge x h hal T ν book Q rows B hU

end Holant.Pauli.Sites.Selection.Plan.Viewed
