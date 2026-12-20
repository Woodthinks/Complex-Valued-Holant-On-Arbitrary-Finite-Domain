import Holant.ResidueTerminalIntegralBlock
import Holant.MachineTerminalBlockFactors
import Holant.ResidueTerminalBlockRescale

/-! An occupied physical book row has integral registered and pure
factors in the same place as the terminal block. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open Channel.Filtration.Rigid.Pieces
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)

local notation "s" => ((W).retainedAt f v a.val)
local notation "R" => (((W).compatibleSet f v a.val T.ready))
local notation "P" => (T.ready.LeftOut s)

/-- The reduced physical block factors into the registered residual
row and one nonzero matrix per actual pure pair. The toral unit
correction is absorbed at the two ends of each pair. -/
theorem native_block_factorization :
    ∃ (c : kˣ) (reg : Slice ((W).Row v a.val) s → n.place.A)
      (pair : ∀ p : P,Matrix ((W).Row v a.val p.val.val.1) ((W).Row v a.val p.val.val.2) k),
      (∀ x : Config ((W).Row v a.val),
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val x) =
          (c : k) * (n.place.reduce (reg (fun i => x i.val)) *
            ∏ p : P,pair p (x p.val.val.1) (x p.val.val.2))) ∧
      (∃ z : ℂ,z ≠ 0 ∧ n.place.A.subtype ∘ reg = z • Book.residualRow a T) ∧
      ∀ p : P,pair p ≠ 0 := by
  exact (R).rescale_pair_factors n.place.reduce (book.bookLift v a)
    (fun x => Descent.reduce n.place n.actualPrimal v ((B).word v a.val x))
    (fun reg => ∃ z : ℂ,z ≠ 0 ∧ n.place.A.subtype ∘ reg = z • Book.residualRow a T)
    (fun pair => ∀ p : P,∃ z : ℂ,(pair p).map n.place.A.subtype = z • Book.pureRow a T p)
    (book.book_integral_block v a T) (book.native_slot_factors_reduce v a)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
