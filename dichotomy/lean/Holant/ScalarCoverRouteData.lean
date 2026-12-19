import Holant.ScalarCoverSplitData

/-! Numbering the actual unregistered cover wires converts the pure
portion of the sum to the oriented cycle evaluator. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

def numberedRead {J L : Type} (A : J → Type) (s : J ≃ L) (j : J) {T : Type}
    (r : A j ≃ T) : A (s.symm (s j)) ≃ T :=
  (Equiv.cast (congrArg A (s.symm_apply_apply j))).trans r

theorem numberedRead_coord {J L : Type} (A : J → Type) (s : J ≃ L) (j : J) {T : Type}
    (r : A j ≃ T) (z : ∀ j, A j) :
    numberedRead A s j r (z (s.symm (s j))) = r (z j) := by
  have transport {u v : J} (h : u = v) : Equiv.cast (congrArg A h) (z u) = z v := by
    subst v
    rfl
  exact congrArg r (transport (s.symm_apply_apply j))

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

def routeEnds : CoverPair x T × Bool ≃ Fin n × Bool :=
  (B.pureEnds edge x h hal T).trans (idx.prodCongr (Equiv.refl Bool))

abbrev routeCarrier (i : Fin n) : Type :=
  B.axisCarrier x (idx.symm i).val

def routeRead (p : CoverPair x T) (b : Bool) :
    B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,b)).1 ≃
      W.Row p.1.2 (x p.1.1 p.1.2).val ((T p.1).ready.tip p.2.val b) :=
  numberedRead (fun u : B.PureWire edge x => B.axisCarrier x u.val) idx
    (B.pureWireAt edge x h hal T p b) (B.axisRead edge x h p.1 ((T p.1).ready.tip p.2.val b)).symm

def routeTable (M : ∀ p : CoverPair x T, PairTable x T p) (p : CoverPair x T) :
    Matrix (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,false)).1)
      (B.routeCarrier edge x idx (B.routeEnds edge x h hal T idx (p,true)).1) ℂ :=
  (M p).submatrix (B.routeRead edge x h hal T idx p false) (B.routeRead edge x h hal T idx p true)

def routeSum (M : ∀ p : CoverPair x T, PairTable x T p) : ℂ :=
  ∑ z : ∀ i, B.routeCarrier edge x idx i, ∏ p : CoverPair x T,
    B.routeTable edge x h hal T idx M p (z (B.routeEnds edge x h hal T idx (p,false)).1)
      (z (B.routeEnds edge x h hal T idx (p,true)).1)

end Holant.Pauli.Sites.Selection.Plan.Viewed
