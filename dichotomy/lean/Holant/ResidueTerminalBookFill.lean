import Holant.ResidueTerminalBookLive
import Holant.MachineTerminalBlockFactors
import Holant.ChannelFlagRetainedAxis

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

def bookBlockFill (reg : Slice ((W).Row v a.val) s)
    (left : ∀ p : P,(W).Row v a.val p.val.val.1)
    (right : ∀ p : P,(W).Row v a.val p.val.val.2) : Config ((W).Row v a.val) :=
  (R).letters.symm (reg,fun p => (left p,right p))

theorem bookBlockFill_register (reg : Slice ((W).Row v a.val) s)
    (left : ∀ p : P,(W).Row v a.val p.val.val.1)
    (right : ∀ p : P,(W).Row v a.val p.val.val.2) :
    (fun i : s => book.bookBlockFill v a T reg left right i.val) = reg := by
  have h := congrArg Prod.fst ((R).letters.apply_symm_apply (reg,fun p => (left p,right p)))
  exact h

theorem bookBlockFill_left (reg : Slice ((W).Row v a.val) s)
    (left : ∀ p : P,(W).Row v a.val p.val.val.1)
    (right : ∀ p : P,(W).Row v a.val p.val.val.2) (p : P) :
    book.bookBlockFill v a T reg left right p.val.val.1 = left p := by
  have h := congrArg (fun z => (z.2 p).1) ((R).letters.apply_symm_apply (reg,fun p => (left p,right p)))
  exact h

theorem bookBlockFill_right (reg : Slice ((W).Row v a.val) s)
    (left : ∀ p : P,(W).Row v a.val p.val.val.1)
    (right : ∀ p : P,(W).Row v a.val p.val.val.2) (p : P) :
    book.bookBlockFill v a T reg left right p.val.val.2 = right p := by
  have h := congrArg (fun z => (z.2 p).2) ((R).letters.apply_symm_apply (reg,fun p => (left p,right p)))
  exact h

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
