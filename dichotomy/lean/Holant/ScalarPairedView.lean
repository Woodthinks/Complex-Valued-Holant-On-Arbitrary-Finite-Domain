import Holant.ScalarCoverBooks
import Holant.ScalarEmpiricalNormal

/-! The branch labels do not depend on the completion of the active
columns to a unitary matrix. Cover calculations may use a paired
completion of the selected placement. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change
open Channel.Filtration.Physical (Input)
open PhaseFlow
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B B' : P.Viewed) (f : Input ℂ D I)

theorem branchNetwork_eq : B.branchNetwork f = B'.branchNetwork f := by
  unfold branchNetwork
  apply congrArg (Network.mk (fun c side => (pin.symm (c,side)).1))
  funext c side a
  exact eq_of_heq ((B.branchNetwork_label_heq (f := f) c side a).trans
    (B'.branchNetwork_label_heq (f := f) c side a).symm)

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Channel Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M)

theorem unitCover_of_paired_view (t : ∀ u,Local.Directions (s.r.localDirections u))
    {L : Set ℂ} (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w)
    (h : ∀ B : P.plan.Viewed,
      (∀ e,B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ) →
      ({ P with viewed := B } : Placed s M).UnitCover t book) : P.UnitCover t book := by
  obtain ⟨B,hB⟩ := P.plan.view_paired rfl (fun _ => rfl) s.dual P.opposite s.adjusted t
  intro Ω _ _ _ edge x hx
  have he := P.viewed.branchNetwork_eq B (s.r.updated s.adjusted t)
  rw [he] at hx
  exact h B hB Ω edge x hx

end Holant.Many.Restart.EmpiricalScan.Placed
