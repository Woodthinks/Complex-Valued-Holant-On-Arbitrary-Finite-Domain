import Holant.ScalarCoverIntegralIndexedDet
/-! The determinant law follows from normalization in every indexed row. -/
set_option autoImplicit false
set_option maxHeartbeats 30000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

section Family
variable {J : Type} (site : J → V)
  (occ : ∀ j, Occupied W f (site j))
  (block : ∀ j, Block (A:=A) (F:=F) (f:=f) (site j) (occ j).val)
  (pos : ∀ j, (block j).ready.LeftOut (W.retainedAt f (site j) (occ j).val))
  (pair : ∀ j, Matrix (W.Row (site j) (occ j).val (pos j).val.val.1)
    (W.Row (site j) (occ j).val (pos j).val.val.2) ν.A)

omit [DecidableEq D] in
theorem IndexedPairDet.of_row_maps
    (norm : ∀ j, Book.NormalizedPair (occ j) (block j) (pos j) ((pair j).map ν.A.subtype)) :
    IndexedPairDet ν site occ block pos pair :=
  IndexedPairDet.of_normalized ν site occ block pos pair norm

end Family

abbrev ReducedRows (a : IntegralRows ν book x T) : Prop :=
  IndexedPairDet (A:=A) (F:=F) (J:=CoverPair x T) ν
    (fun p => p.1.2) (fun p => x p.1.1 p.1.2)
    (fun p => T p.1) (fun p => p.2) a.pure

omit [DecidableEq D] in
theorem PureNormalization.reduced_det {a : IntegralRows ν book x T}
    (ha : PureNormalization x T ν book a) : ReducedRows x T ν book a :=
  IndexedPairDet.of_row_maps (f:=f) (A:=A) (F:=F) (J:=CoverPair x T) ν
    (fun p => p.1.2) (fun p => x p.1.1 p.1.2)
    (fun p => T p.1) (fun p => p.2) a.pure ha

end Holant.Pauli.Sites.Selection.Plan.Viewed
