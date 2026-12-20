import Holant.ResidueTerminalBookBondSlice
import Holant.ResidueTerminalBookNorm

/-! Any actual bonded pair has an invertible reduced book slice,
including pairs that are kept in the registered tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open PhaseFlow.Palette Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Toral
  Oracle.Chart.Weyl Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

theorem bond_book_slice_invertible (bond : T.ready.Bond i j) :
    ∃ (z : PairRest (D := (W).Row v a.val) i j)
      (R : Matrix ((W).Row v a.val j) ((W).Row v a.val i) k),
      let A : Matrix ((W).Row v a.val i) ((W).Row v a.val j) n.place.A := fun x y =>
        book.bookLift v a ((pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z))
      A.map n.place.reduce * R = 1 ∧ R * A.map n.place.reduce = 1 := by
  obtain ⟨z,live,prop⟩ := book.bond_slice_proportional v a T i j different bond
  let A : Matrix ((W).Row v a.val i) ((W).Row v a.val j) n.place.A := fun x y =>
    book.bookLift v a ((pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z))
  have source : A.map n.place.A.subtype = readPairColumn i j different ((book.table v).g a) z := by
    ext x y
    exact book.bookLift_complex v a _
  have residual : A.map n.place.reduce ≠ 0 := by
    intro zero
    apply live
    ext x y
    by_contra nonzero
    have nz := (book.bookLift_reduce_ne_zero v a
      ((pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z))).mpr nonzero
    exact nz (congrFun (congrFun zero x) y)
  have dim : Fintype.card ((W).Row v a.val i) = Fintype.card ((W).Row v a.val j) := bond.same.symm
  have bound : Fintype.card ((W).Row v a.val i) ≤ Fintype.card D :=
    ((W).item ⟨v,i.1⟩).L.slot_le (a.val i.1) i.2
  have listed (x y) : n.place.A.subtype (A x y) ∈ bookEntries D b M J := by
    rw [show n.place.A.subtype (A x y) =
      (book.table v).g a ((pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z)) from
        book.bookLift_complex v a _]
    exact (book.table v).listed a _
  have avoid : n.place.Avoids (protect (detNormalized (bookEntries D b M J) (Fintype.card D))) := by
    intro value belongs nonzero
    exact n.conditions.extraUnits value (.inr (.inl (.inl (.inl (.inr belongs))))) nonzero
  obtain ⟨R,hR⟩ := proportional_integral_slice_invertible n.place dim A bound listed
    (by rw [source]; exact prop) avoid residual
  exact ⟨z,R,hR⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
