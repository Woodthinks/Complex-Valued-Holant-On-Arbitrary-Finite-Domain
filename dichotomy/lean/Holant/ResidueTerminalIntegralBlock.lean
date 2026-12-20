import Holant.ResidueTerminalBookFill
import Holant.ResidueTerminalFactorFill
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

/-- The registered factor has the original physical residual ray, and
each integral pair has the original physical pair ray. -/
theorem book_integral_block :
    ∃ (reg : Slice ((W).Row v a.val) s → n.place.A)
      (pair : ∀ p : P,Matrix ((W).Row v a.val p.val.val.1) ((W).Row v a.val p.val.val.2) n.place.A),
      (∀ x : Config ((W).Row v a.val),
        n.place.reduce (book.bookLift v a x) = n.place.reduce (reg (fun i => x i.val)) *
          ∏ p : P,(pair p).map n.place.reduce (x p.val.val.1) (x p.val.val.2)) ∧
      (∃ c : ℂ,c ≠ 0 ∧ n.place.A.subtype ∘ reg = c • Book.residualRow a T) ∧
      (∀ p : P,∃ c : ℂ,(pair p).map n.place.A.subtype = c • Book.pureRow a T p) ∧
      ∀ p : P,(pair p).map n.place.reduce ≠ 0 := by
  have nz : (book.table v).κ a * T.c ≠ 0 := mul_ne_zero ((book.table v).phase_ne_zero a)
    (fun z => T.nz (by simp [z]))
  refine physical_block_of_fill («R» := Slice ((W).Row v a.val) s) (J := P) (X := fun p : P => (W).Row v a.val p.val.val.2)
    (Y := fun p : P => (W).Row v a.val p.val.val.1) n.place
    (book.bookLift v a) (fun x (i : s) => x i.val) (fun x p => x p.val.val.1)
    (fun x p => x p.val.val.2) (book.bookBlockFill v a T) ?_
    (book.bookBlockFill_register v a T) (book.bookBlockFill_left v a T)
    (book.bookBlockFill_right v a T) (Book.residualRow a T) (Book.pureRow a T)
    _ (inv_ne_zero nz) ?_ ?_
  · exact (R).letters.symm_apply_apply
  · intro z
    exact (book.bookLift_complex v a z).trans ((book.table v).factorization a T z)
  · obtain ⟨z,hz⟩ := (book.table v).nonzero_row a
    exact ⟨z,(book.bookLift_reduce_ne_zero v a z).mpr hz⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
