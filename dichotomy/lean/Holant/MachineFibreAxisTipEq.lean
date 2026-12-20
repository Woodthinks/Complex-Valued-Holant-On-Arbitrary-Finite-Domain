import Holant.MachineFibreAxisNamedTips

/-! The directed port table is the moved matrix of its retained pair. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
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
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

/-- Keep the typed pair and its change of basis on a single abstract row.
Specializing the row does not require a new matrix multiplication proof. -/
abbrev tipTable (u : Ω × V) (R : CoverBlock (A := A) (F := F) x u) (p : R.ready.Pairs) :=
  Change.Ready.Retained.moved R.Q (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val) p

omit [DecidableEq D] in
set_option maxHeartbeats 9000 in
theorem retained_pair_physical (q : CoverRetainedPair x T) :
    HEq (physicalRetainedPair q) (tipTable (A := A) (F := F) x q.1 (T q.1) q.2.val) :=
  HEq.refl (physicalRetainedPair q)

end Holant.Pauli.Sites.Selection.Plan.Viewed
