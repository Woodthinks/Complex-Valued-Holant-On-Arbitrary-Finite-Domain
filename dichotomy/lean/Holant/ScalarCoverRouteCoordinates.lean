import Holant.ScalarCoverRouteRead
import Holant.ScalarCoverRouteEnds

/-! Numbering the actual unregistered cover wires converts the pure
portion of the sum to the oriented cycle evaluator. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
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
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

omit [Fintype Ω] [DecidableEq Ω] in
theorem routeRead_coord (z : B.PureWord edge x) (p : CoverPair x T) (b : Bool) :
    B.routeRead edge x h hal T idx p b
      (z (idx.symm (B.routeEnds edge x h hal T idx (p,b)).1)) = B.pureCoordinate edge x h hal T z p b := by
  let u := B.pureWireAt edge x h hal T p b
  let t := (T p.1).ready.tip p.2.val b
  let r := (B.axisRead edge x h p.1 t).symm
  unfold routeRead pureCoordinate
  exact numberedRead_coord (fun u : B.PureWire edge x => B.axisCarrier x u.val) idx u r z

end Holant.Pauli.Sites.Selection.Plan.Viewed
