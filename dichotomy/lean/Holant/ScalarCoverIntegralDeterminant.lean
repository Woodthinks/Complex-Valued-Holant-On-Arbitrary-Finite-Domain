import Holant.ScalarCoverIntegralRows
import Holant.ScalarBookPurePalette


/-! The determinant of each square reindexing descends through a residue map. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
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

theorem enumeratedDet_reduce_one {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ν.A) (h : Fintype.card X = Fintype.card Y)
    (unit : enumeratedDet (M.map ν.A.subtype) h = 1) :
    enumeratedDet (M.map ν.reduce) h = 1 := by
  let S := M.submatrix (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm
    (Fintype.equivFinOfCardEq h.symm).symm
  have lifted : ν.A.subtype S.det = 1 := (ν.A.subtype.map_det S).trans unit
  have exactUnit : S.det = 1 := Subtype.ext lifted
  change (S.map ν.reduce).det = 1
  exact (ν.reduce.map_det S).symm.trans ((congrArg ν.reduce exactUnit).trans (map_one ν.reduce))

end Holant.Pauli.Sites.Selection.Plan.Viewed
