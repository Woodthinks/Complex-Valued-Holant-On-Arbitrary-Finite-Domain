import Holant.ResidueTerminalUnitProduct
import Holant.ResidueTerminalNativeBookSlice
import Holant.ResidueTerminalTracePairAlong
import Holant.MachineRoutePairProjectiveReindex
import Holant.ResidueTerminalPhysicalLiveMatch
import Holant.ResidueTerminalVisitBranchPure
import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot

/-! A weighted native slice and its inverse in a fixed pair of frames. -/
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

set_option maxHeartbeats 1450000 in
theorem aligned_pair_certificate
    {I₀ I₁ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁]
    (leftLetter : I₀ ≃ (W).Row v a.val i)
    (rightLetter : I₁ ≃ (W).Row v a.val j) (align : I₀ ≃ I₁)
    (slice : PairRest (D := (W).Row v a.val) i j)
    (P : Matrix I₀ I₁ k) (Q : Matrix I₀ I₀ k)
    (origin : P = (readPairColumn i j different (fun w =>
      Descent.reduce n.place n.actualPrimal v ((view).word v a.val w)) slice).submatrix
        leftLetter rightLetter)
    (inv : P.submatrix id align * Q = 1 ∧ Q * P.submatrix id align = 1) :
    let ν := n.place
    ∃ (c : ν.Aˣ) (h : ∀ k,(W).Row v a.val k → ν.Aˣ)
      (ref : Pauli.Change.Config ((W).Row v a.val))
      (back : Matrix (I₀) (I₀) (k)),
      (∀ k u,ν.A.subtype (h k u).val =
        book.nativeSlotPart v a k u /
          book.nativeSlotPart v a k (ref k)) ∧
      (∀ k ∈ (W).retainedAt (f) v a.val,
        ∀ u,h k u = 1) ∧
      let scalar := c * ∏ k : ({i,j}ᶜ : Finset ((W).Positions v)),
        h k.val (slice k)
      let first := leftLetter
      let second := rightLetter
      let B := ((readPairColumn i j different
        (fun q => ν.reduce (book.bookLift v a q)) slice).submatrix first second).submatrix id align
      let C := ((readPairColumn i j different
        (fun q => ν.A.subtype (book.bookLift v a q)) slice).submatrix first second).submatrix id align
      let L := Matrix.diagonal (fun x => ν.reduce (h i (first x)).val)
      let R := Matrix.diagonal (fun x => ν.reduce (h j (second (align x))).val)
      ν.reduce scalar.val ≠ 0 ∧
      P.submatrix id align = ν.reduce scalar.val • (L * B * R) ∧
      B * back = 1 ∧ back * B = 1 ∧
      Along ν C B ∧ Along ν C⁻¹ back := by
  dsimp only
  let ν := n.place
  obtain ⟨c,h,ref,retained,ratio,weighted⟩ := book.native_book_slice_weighted
    v a i j different
  let scalar := c * ∏ k : ({i,j}ᶜ : Finset ((W).Positions v)),
    h k.val (slice k)
  let first := leftLetter
  let second := rightLetter
  let B := ((readPairColumn i j different
    (fun q => ν.reduce (book.bookLift v a q)) slice).submatrix first second).submatrix id align
  let C := ((readPairColumn i j different
    (fun q => ν.A.subtype (book.bookLift v a q)) slice).submatrix first second).submatrix id align
  let leftUnit : I₀ → (k)ˣ := fun x => Units.map ν.reduce (h i (first x))
  let rightUnit : I₀ → (k)ˣ := fun x => Units.map ν.reduce (h j (second (align x)))
  let L := Matrix.diagonal (fun x => (leftUnit x : k))
  let L' := Matrix.diagonal (fun x => ((leftUnit x)⁻¹ : (k)ˣ).val)
  let R := Matrix.diagonal (fun x => (rightUnit x : k))
  let R' := Matrix.diagonal (fun x => ((rightUnit x)⁻¹ : (k)ˣ).val)
  have native : P.submatrix id align = ν.reduce scalar.val • (L * B * R) := by
    rw [origin,(weighted slice).2,slotWeightedPair_diagonal]
    ext x y
    simp [ν,scalar,first,second,B,L,R,leftUnit,rightUnit,Matrix.mul_apply,
      Matrix.diagonal_apply,Units.val_mul,map_mul,map_prod,mul_assoc]
  have leftInv : L' * L = 1 := (Oracle.Transfer.diagonal_units_inverse leftUnit).1
  have rightInv : R * R' = 1 := (Oracle.Transfer.diagonal_units_inverse rightUnit).2
  have scalarLive : ν.reduce scalar.val ≠ 0 := by
    exact (scalar.isUnit.map ν.reduce).ne_zero
  let back := ν.reduce scalar.val • (R * Q * L)
  have inverse : B * back = 1 ∧ back * B = 1 :=
    Oracle.Transfer.projective_middle_inverse _ _ _ L L' R R' _ leftInv rightInv native
      inv.1 inv.2
  have along : Along ν C B := by
    have h := (Along.native_pair_slice ν i j different
      (fun q => book.bookLift v a q) slice).submatrix first second
    exact h.submatrix id align
  obtain ⟨_,_,alongBack⟩ := Along.integral_slice_inverse ν along inverse.1 inverse.2
  exact ⟨c,h,ref,back,ratio,retained,scalarLive,native,inverse.1,inverse.2,along,alongBack⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
