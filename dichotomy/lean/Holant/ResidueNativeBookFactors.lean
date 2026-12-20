import Holant.ResidueNativeSlotParts

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.ReplayOp Change Slot.Array
open Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

def bookLift (v : Fin G.vertices) (a : Occupied W f v) (x : Config ((W).Row v a.val)) : n.place.A :=
  if h : (book.table v).g a x = 0 then 0 else
    (n.place.unitLift (n.conditions.extraUnits _ (.inl (.inl ((book.table v).listed a x))) h)).val

theorem bookLift_complex (v : Fin G.vertices) (a : Occupied W f v) (x : Config ((W).Row v a.val)) :
    n.place.A.subtype (book.bookLift v a x) = (book.table v).g a x := by
  unfold bookLift
  split
  · exact (map_zero n.place.A.subtype).trans (by assumption : (book.table v).g a x = 0).symm
  · rfl

/-- The finite-book coefficient and every slot factor specialize in the
same place as the input. Retained coefficients have no slot correction. -/
theorem native_slot_factors_reduce (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ (c : kˣ) (h : ∀ i,(W).Row v a.val i → kˣ),
      (∀ x : Config ((W).Row v a.val),
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val x) =
          ((c : k) * ∏ i,(h i (x i) : k)) * n.place.reduce (book.bookLift v a x)) ∧
      ∀ i ∈ (W).retainedAt f v a.val, ∀ u,h i u = 1 := by
  obtain ⟨c,h,eq,retained⟩ := book.native_slot_factors v a
  refine ⟨Units.map n.place.reduce.toMonoidHom c,fun i u => Units.map n.place.reduce.toMonoidHom (h i u),?_,?_⟩
  · intro x
    have lifted : n.actualPrimal v ((B).word v a.val x) =
        (c.val * ∏ i,(h i (x i)).val) * book.bookLift v a x := by
      apply n.place.A.subtype_injective
      rw [map_mul,map_mul,map_prod,book.bookLift_complex]
      exact eq x
    change n.place.reduce (n.actualPrimal v ((B).word v a.val x)) = _
    rw [lifted,map_mul,map_mul,map_prod]
    rfl
  · intro i hi u
    exact (congrArg (Units.map n.place.reduce.toMonoidHom) (retained i hi u)).trans (map_one _)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
