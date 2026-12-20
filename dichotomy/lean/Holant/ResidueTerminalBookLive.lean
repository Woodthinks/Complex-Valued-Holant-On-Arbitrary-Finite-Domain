import Holant.ResidueNativeBookFactors
import Holant.ScalarBookRetained

/-! Every occupied row of the actual finite book has a nonzero entry
after reduction at the same place as the terminal scan. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

theorem bookLift_reduce_ne_zero (v : Fin G.vertices) (a : Occupied W f v)
    (x : Config ((W).Row v a.val)) :
    n.place.reduce (book.bookLift v a x) ≠ 0 ↔ (book.table v).g a x ≠ 0 := by
  by_cases zero : (book.table v).g a x = 0
  · simp [zero,bookLift]
  · let unit : n.place.Aˣ := n.place.unitLift
      (n.conditions.extraUnits _ (.inl (.inl ((book.table v).listed a x))) zero)
    have nz : n.place.reduce unit.val ≠ 0 := (Units.map n.place.reduce.toMonoidHom unit).ne_zero
    rw [bookLift,dite_eq_right zero]
    exact iff_of_true nz zero

theorem occupied_native_nonzero (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ x : Config ((W).Row v a.val),
      Descent.reduce n.place n.actualPrimal v ((B).word v a.val x) ≠ 0 := by
  obtain ⟨c,h,read,_⟩ := book.native_slot_factors_reduce v a
  obtain ⟨x,hx⟩ := (book.table v).nonzero_row a
  refine ⟨x,?_⟩
  rw [read x]
  exact mul_ne_zero (mul_ne_zero c.ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => (h i (x i)).ne_zero))
    ((book.bookLift_reduce_ne_zero v a x).mpr hx)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
