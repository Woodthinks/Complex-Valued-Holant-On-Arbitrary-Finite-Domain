import Holant.ScalarCoverRouteRead
import Holant.ScalarTypedCycleDet
import Holant.ScalarBookRetained

/-! Numbering the two ends of an unregistered pair preserves the
equality of their dimensions and the normalized determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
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
  (hal : Aligned N.sides pin)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

omit [Fintype Ω] [DecidableEq Ω] in
theorem routeTable_det (M : ∀ p : CoverPair x T, PairTable x T p)
    (hM : ∀ p, enumeratedDet (M p) (Book.pair_card (x p.1.1 p.1.2) (T p.1) p.2) = 1)
    (p : CoverPair x T)
    (d : Fintype.card (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,false)).1) =
      Fintype.card (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,true)).1)) :
    enumeratedDet (B.routeTable edge x h hal T idx M p) d = 1 := by
  have nonemptyAt (i : Fin n) : Nonempty (B.routeCarrier edge x idx i) :=
    (W.item (headAt pin (idx.symm i).val.1.2)).L.live _ _
  let _ := nonemptyAt (B.routeEnds edge x h hal T idx (p,false)).1
  let _ := nonemptyAt (B.routeEnds edge x h hal T idx (p,true)).1
  exact (enumeratedDet_restrict_heq (M p)
    (B.routeRead edge x h hal T idx p false) (B.routeRead edge x h hal T idx p true)
    (B.routeRead_heq edge x h hal T idx p false) (B.routeRead_heq edge x h hal T idx p true)
    (Book.pair_card (x p.1.1 p.1.2) (T p.1) p.2) d).trans (hM p)

omit [Fintype Ω] [DecidableEq Ω] in
theorem routeTable_dims (p : CoverPair x T) :
    Fintype.card (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,false)).1) =
      Fintype.card (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,true)).1) :=
  (Fintype.card_congr (B.routeRead edge x h hal T idx p false)).trans
    ((Book.pair_card (x p.1.1 p.1.2) (T p.1) p.2).trans
      (Fintype.card_congr (B.routeRead edge x h hal T idx p true)).symm)

end Holant.Pauli.Sites.Selection.Plan.Viewed
