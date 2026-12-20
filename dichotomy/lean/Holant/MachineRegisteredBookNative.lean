import Holant.MachineRegisteredBookCoefficients
import Holant.MachineRegisteredBookGauge

/-! The native row uses diagonal units on the same physical frame.
Every retained label is fixed, and the primal field is the actual input. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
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
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)

local notation "row₀" => ((W).Row v a.val)
local notation "U₀" => (fun i => (rowFrame n.placement.slots v a.val i).val)
local notation "ket₀" => (T.c • (W).ketAt f v a.val)

set_option maxHeartbeats 920000 in
theorem native_coefficients :
    ∃ h : ∀ i,row₀ i → n.place.Aˣ,
      (∀ i ∈ (W).retainedAt f v a.val,∀ u,h i u = 1) ∧
      (let C := fun i => Matrix.diagonal (fun u => n.place.A.subtype (h i u).val) * U₀ i
       ∃ C' : ∀ i,Channel.Op (row₀ i),
         (∀ i,C i * C' i = 1 ∧ C' i * C i = 1) ∧
         ∃ Q : Coefficients n.place ket₀ C,
           Q.primal = (fun z => n.actualPrimal v ((B).word v a.val z)) ∧
           Q.x = (fun z => Descent.reduce n.place n.actualPrimal v ((B).word v a.val z))) := by
  obtain ⟨c,h,factor,retained⟩ := book.native_slot_factors v a
  obtain ⟨back,inv,Q,primal,_⟩ := book.book_coefficients v a T
  obtain ⟨V,pair⟩ := Coefficients.slotFrame_inverse (ν := n.place) (C := U₀) h back (fun i => (inv i).1)
  have read : (Coefficients.rephase (ν := n.place) c h Q).primal =
      (fun z => n.actualPrimal v ((B).word v a.val z)) := by
    funext z
    change (Coefficients.slotWeight (ν := n.place) c h z).val * Q.primal z = _
    apply n.place.A.subtype_injective
    have prod : (∏ i,h i (z i)).val = ∏ i,(h i (z i)).val := map_prod (Units.coeHom n.place.A) _ _
    rw [primal,Coefficients.slotWeight,Units.val_mul,prod,map_mul,map_mul,map_prod,book.bookLift_complex]
    exact (factor z).symm
  refine ⟨h,retained,V,pair,Coefficients.rephase (ν := n.place) c h Q,read,?_⟩
  exact congrArg (fun p => n.place.reduce ∘ p) read

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
