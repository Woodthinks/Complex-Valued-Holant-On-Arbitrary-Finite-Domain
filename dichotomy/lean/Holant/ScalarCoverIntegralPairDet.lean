import Holant.ScalarCoverIntegralChosenRow
import Holant.ScalarCoverIntegralDeterminant

/-! Normalized pair rows retain determinant one at the same place. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Cook.Directed Change Finset
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {v : V}
  (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)

open Slot.Toral Oracle.Tour PhaseFlow.Palette

variable {k : Type} [Field k] (ν : Descent.Place k)

def ReducedPairDeterminant (p : T.ready.LeftOut (W.retainedAt f v a.val))
    (U : Matrix (PairLeft a T p) (PairRight a T p) ν.A) : Prop :=
  enumeratedDet (U.map ν.reduce) (pair_card a T p) = 1

theorem NormalizedPair.reduced (p : T.ready.LeftOut (W.retainedAt f v a.val))
    (U : Matrix (PairLeft a T p) (PairRight a T p) ν.A)
    (h : NormalizedPair a T p (U.map ν.A.subtype)) :
    ReducedPairDeterminant a T ν p U :=
  enumeratedDet_reduce_one ν U (pair_card a T p) h.2

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
