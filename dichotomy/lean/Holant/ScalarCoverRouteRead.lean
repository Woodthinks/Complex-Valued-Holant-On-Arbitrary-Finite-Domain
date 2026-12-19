import Holant.ScalarCoverRouteData
import Holant.ScalarCoverFrames

/-! Numbered cover reads preserve the underlying axis coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

def ReadsSame {X Y : Type} (r : X ≃ Y) : Prop :=
  ∀ x, HEq (r x) x

private theorem read_heq {J L : Type} (A : J → Type) (s : J ≃ L) (j : J)
    {T : Type} (r : T ≃ A j) (hr : ReadsSame r) :
    ReadsSame (numberedRead A s j r.symm) := by
  intro x
  let h := congrArg A (s.symm_apply_apply j)
  have he := hr (r.symm (Equiv.cast h x))
  rw [Equiv.apply_symm_apply] at he
  exact he.symm.trans (cast_heq h x)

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
theorem routeRead_heq (p : CoverPair x T) (b : Bool) :
    ReadsSame (B.routeRead edge x h hal T idx p b) := by
  let i := (T p.1).ready.tip p.2.val b
  have same : ReadsSame (B.axisRead edge x h p.1 i) := B.axisRead_heq edge x h p.1 i
  unfold routeRead
  exact read_heq (fun u : B.PureWire edge x => B.axisCarrier x u.val) idx
    (B.pureWireAt edge x h hal T p b) (B.axisRead edge x h p.1 i) same

end Holant.Pauli.Sites.Selection.Plan.Viewed
