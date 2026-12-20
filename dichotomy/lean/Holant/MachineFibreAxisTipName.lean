import Holant.MachineFibreAxisNamedTips

/-! Identify retained port numbers before unfolding the local pure family. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)

theorem keptTipValues (p : h.Taken s) : (fun b => (r.keptEnd p b).val) = h.tip p.val := rfl

end Holant.Pauli.Change.Ready.Retained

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
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

omit [DecidableEq D] in
set_option maxHeartbeats 6000 in
theorem retained_pair_tips (q : CoverRetainedPair x T) :
    (fun b => (retainedPairPort x T q b).val) = (T q.1).ready.tip q.2.val :=
  (W.compatibleSet f q.1.2 (x q.1.1 q.1.2).val (T q.1).ready).keptTipValues q.2

end Holant.Pauli.Sites.Selection.Plan.Viewed
