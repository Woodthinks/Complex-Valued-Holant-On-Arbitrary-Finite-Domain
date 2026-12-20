import Holant.ScalarCoverFibreWeightedRows
import Holant.SharedTheorem
import Holant.ExplicitApplication
import Holant.ScalarCoverSplit
import Holant.ScalarCoverFrames
import Holant.ScalarPairedView

/-! The numbered fibre contracts precisely the phase-free tensor of its
compatible cover occupation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) ℂ)

/-- The active axis sum is independent of how the displayed columns
were completed to a unitary. A paired completion can be used to evaluate
the physical trace even when the original view was chosen independently. -/
theorem cover_phaseFree_axes_of_paired_view {L : Set ℂ} (book : ∀ v, Book F f L v)
    (B' : P.Viewed) (paired : ∀ e, B'.U (pin.symm (e,true)) = (B'.U (pin.symm (e,false)))ᴴᵀ) :
    trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) =
      ∑ y : ∀ e, B.axisCarrier x e, ∏ u, (book u.2).g (x u.1 u.2) (B.axisRows edge x h y u) := by
  have h' := h
  rw [B.branchNetwork_eq B' f] at h'
  have carrier (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) :
      B'.axisCarrier x e = B.axisCarrier x e := by
    have sector : B'.coverSector x e.1 = B.coverSector x e.1 := by
      unfold coverSector
      rw [B.branchNetwork_eq B' f]
    exact congrArg (fun j => (W.item (headAt pin e.1.2)).L.T j e.2) sector
  let changeView : (∀ e, B'.axisCarrier x e) ≃ (∀ e, B.axisCarrier x e) :=
    Equiv.piCongrRight fun e => Equiv.cast (carrier e)
  rw [B'.cover_phaseFree_axes edge x h' book paired]
  apply Fintype.sum_equiv changeView
  intro y
  have same (a b : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) (eq : a = b) :
      HEq (y a) (changeView y b) := by
    subst b
    exact (cast_heq (carrier a) (y a)).symm
  refine Finset.prod_congr rfl fun u _ => congrArg ((book u.2).g (x u.1 u.2)) ?_
  funext i
  have slot : (B'.axisPin edge ⟨u,i⟩).1 = (B.axisPin edge ⟨u,i⟩).1 := by
    refine Sigma.ext rfl ?_
    exact ((B'.rename ⟨u.2,i.1⟩).on_axis i.2).trans ((B.rename ⟨u.2,i.1⟩).on_axis i.2).symm
  have left := B'.axisRead_heq edge x h' u i ((B'.axisRead edge x h' u i).symm
    (y (B'.axisPin edge ⟨u,i⟩).1))
  have right := B.axisRead_heq edge x h u i ((B.axisRead edge x h u i).symm
    (changeView y (B.axisPin edge ⟨u,i⟩).1))
  rw [Equiv.apply_symm_apply] at left right
  exact eq_of_heq (left.symm.trans ((same _ _ slot).trans right))

shared_theorem cover_phaseFree_solverFibre_of_rows {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (reg : KeptTable x) (M : ∀ p : CoverPair x T, PairTable x T p)
    (localRows : RowSeparation x T book reg M) :=
  (B.cover_phaseFree_axes edge x h book hU).trans
    (Eq.symm (apply_raw% (B.solverFibre_full_rows edge x h hal T Q reg M)
      (fun (u : Ω × V) => (book u.2).g (x u.1 u.2)) localRows))

shared_theorem solverFibre_value_of_row_separation {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (reg : KeptTable x) (M : ∀ p : CoverPair x T, PairTable x T p)
    (localRows : RowSeparation x T book reg M) :=
  (B.cover_phaseFree_solverFibre_of_rows edge x h hal T Q book hU reg M localRows).symm.trans
    (B.cover_phaseFree_split edge x h hal T book hU reg M localRows)

end Holant.Pauli.Sites.Selection.Plan.Viewed
