import Holant.ResiduePhaseBookInverse
import Holant.ResidueTerminalBookSlicePhysical

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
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
local notation "view" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

set_option maxHeartbeats 1350000 in
theorem aligned_complex_slice
    {I₀ I₁ : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] [Fintype I₁] [DecidableEq I₁]
    (leftLetter : I₀ ≃ (W).Row v a.val i)
    (rightLetter : I₁ ≃ (W).Row v a.val j) (align : I₀ ≃ I₁)
    (slice : PairRest (D := (W).Row v a.val) i j)
    (P : Matrix I₀ I₁ k) (Q : Matrix I₀ I₀ k)
    (origin : P = (readPairColumn i j different (fun w =>
      Descent.reduce n.place n.actualPrimal v ((view).word v a.val w)) slice).submatrix
        leftLetter rightLetter)
    (inv : P.submatrix id align * Q = 1 ∧ Q * P.submatrix id align = 1)
    {scale : ℂ} (scaleLive : scale ≠ 0)
    (paired : Change.Paired (scale • (W).ketAt (f) v a.val)
        i j) :
    let ν := n.place
    let first := leftLetter
    let second := rightLetter
    let C := ((readPairColumn i j different
      (fun q => ν.A.subtype (book.bookLift v a q)) slice).submatrix first second).submatrix id align
    let U := ((rowFrame n.placement.slots v a.val i).val).submatrix first first
    let V := (((rowFrame n.placement.slots v a.val j).val).submatrix second second)ᵀ
    let M := (paired.W.submatrix first second).submatrix id align
    ∃ c : ℂ,c ≠ 0 ∧ C = c • (U * M * (V.submatrix align align)) := by
  dsimp only
  let ν := n.place
  let first := leftLetter
  let second := rightLetter
  let C := ((readPairColumn i j different
    (fun q => ν.A.subtype (book.bookLift v a q)) slice).submatrix first second).submatrix id align
  have Cne : C ≠ 0 := by
    obtain ⟨c,h,ref,back,ratio,retained,scalarLive,weighted,right,left,along,backAlong⟩ :=
      book.aligned_pair_certificate v a i j different leftLetter rightLetter align slice P Q origin inv
    apply Along.source_nonzero_of_residue ν along
    intro zero
    have h := right
    rw [zero,Matrix.zero_mul] at h
    exact zero_ne_one h
  have sliceLive : readPairColumn i j different
      ((book.table v).g a) slice ≠ 0 := by
    intro zero
    apply Cne
    have e : (fun q => ν.A.subtype (book.bookLift v a q)) = (book.table v).g a :=
      funext (book.bookLift_complex v a)
    unfold C
    rw [e,zero]
    rfl
  obtain ⟨c,hc,eq⟩ := book.book_bond_slice_projective v a
    i j different scaleLive paired slice sliceLive
  let U := (rowFrame n.placement.slots v a.val i).val
  let V := (rowFrame n.placement.slots v a.val j).val
  have reindexed := Oracle.Transfer.projective_pair_reindex first second _ paired.W U V c eq
  have aligned := Oracle.Transfer.weighted_pair_align _ _ (U.submatrix first first)
    ((V.submatrix second second)ᵀ) align c reindexed
  refine ⟨c,hc,?_⟩
  simpa [C,first,second,U,V,book.bookLift_complex] using aligned

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
