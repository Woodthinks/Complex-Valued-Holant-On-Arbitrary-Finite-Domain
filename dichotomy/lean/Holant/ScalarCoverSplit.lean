import Holant.ScalarCoverSplitData
import Holant.ScalarCoverPartition

/-! Exact separation of a physical cover after a compatible occupation
is fixed. Registered coordinates and pure routes are summed separately. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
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
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

theorem cover_phaseFree_split {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (reg : KeptTable x) (M : ∀ p : CoverPair x T, PairTable x T p)
    (hlocal : RowSeparation x T book reg M) :
    trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) =
      B.keptSum edge x h hal reg * B.pureSum edge x h hal T M := by
  let value (u : Ω × V) (y : ∀ e, B.axisCarrier x e) := (book u.2).g (x u.1 u.2) (B.axisRows edge x h y u)
  let kept (u : Ω × V) (y : B.KeptWord edge x) := reg u (B.keptRow edge x h hal y u)
  let pure (p : CoverPair x T) (z : B.PureWord edge x) := M p (B.pureCoordinate edge x h hal T z p false)
    (B.pureCoordinate edge x h hal T z p true)
  have hf (y : ∀ e, B.axisCarrier x e) (u : Ω × V) :
      value u y = kept u (fun e => y e.val) *
        ∏ j : (T u).ready.LeftOut (retained x u), pure ⟨u,j⟩ (fun e => y e.val) := by
    let r := B.axisRows edge x h y u
    have hpure : pureLocalTerm x T M u r =
        ∏ j : (T u).ready.LeftOut (retained x u), pure ⟨u,j⟩ (fun e => y e.val) :=
      Finset.prod_congr rfl (fun j _ => congrArg₂ (M ⟨u,j⟩)
        (B.pureCoordinate_restrict edge x h hal T y ⟨u,j⟩ false).symm
        (B.pureCoordinate_restrict edge x h hal T y ⟨u,j⟩ true).symm)
    exact (hlocal u r).trans (congrArg₂ (· * ·)
      (congrArg (reg u) (B.keptRow_restrict edge x h hal y u).symm) hpure)
  have hs := ClassicalSum.Block.split_site_assignment_sum (D:=B.axisCarrier x)
    (J := fun u => (T u).ready.LeftOut (retained x u)) (B.axisRetained edge x) value kept pure hf
  exact (B.cover_phaseFree_axes edge x h book hU).trans hs
end Holant.Pauli.Sites.Selection.Plan.Viewed
