import Holant.ResiduePhaseBookComplex
import Holant.MachineFuseSpots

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
theorem aligned_retained_slice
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
        i j)
    (hitI : (W).hit (f) ((W).point v a.val i))
    (hitJ : (W).hit (f) ((W).point v a.val j)) :
    let first := leftLetter
    let second := rightLetter
    let U := ((rowFrame n.placement.slots v a.val i).val).submatrix first first
    let V := (((rowFrame n.placement.slots v a.val j).val).submatrix second second)ᵀ
    let M := (paired.W.submatrix first second).submatrix id align
    ∃ c : ℂ,c ≠ 0 ∧ Along n.place
      (c • (U * M * (V.submatrix align align))) (P.submatrix id align) := by
  let ν := n.place
  obtain ⟨c,h,ref,back,_,retained,cert⟩ := book.aligned_pair_certificate v a i j different leftLetter rightLetter align slice P Q origin inv
  let scalar := c * ∏ k : ({i,j}ᶜ : Finset ((W).Positions v)),
    h k.val (slice k)
  have hI := retained i (((W).retained_iff f _ _ _).mpr hitI)
  have hJ := retained j (((W).retained_iff f _ _ _).mpr hitJ)
  obtain ⟨w,hw,eq⟩ := book.aligned_complex_slice v a i j different leftLetter rightLetter align slice P Q origin inv scaleLive paired
  obtain ⟨_,weighted,_,_,along,_⟩ := cert
  have one : (Matrix.diagonal (fun _ : I₀ => (1 : k))) = 1 :=
    Matrix.diagonal_one
  simp only [hI,hJ,Units.val_one,map_one,one,Matrix.one_mul,Matrix.mul_one] at weighted
  have hs : ν.A.subtype scalar.val ≠ 0 := (scalar.isUnit.map ν.A.subtype).ne_zero
  have lift := along.smul (show Scalar ν (ν.A.subtype scalar.val) (ν.reduce scalar.val) from
    ⟨scalar.val,rfl,rfl⟩)
  refine ⟨ν.A.subtype scalar.val * w,mul_ne_zero hs hw,?_⟩
  dsimp only at eq ⊢
  rw [weighted,mul_smul,← eq]
  exact lift

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
