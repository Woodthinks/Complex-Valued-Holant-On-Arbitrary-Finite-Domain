import Holant.ResidueTerminalNativeBookSlice

/-! A reindexing of a physical slice transports its two diagonal gauges
and retains the same factor on the other slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem diagonal_entry_factor {K A B : Type} [Field K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P Q : Matrix A B K) (c : K)
    (u : A → K) (v : B → K)
    (entry : ∀ a b,P a b = c * u a * Q a b * v b) :
    P = c • (Matrix.diagonal u * Q * Matrix.diagonal v) := by
  ext a b
  simp [Matrix.mul_apply,Matrix.diagonal_apply,entry,mul_assoc]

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
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

variable {A₁ A₂ : Type}
  (left : A₁ → n.scan.Selection.Row v a.val i) (right : A₂ → n.scan.Selection.Row v a.val j)
  (slice : PairRest (D := n.scan.Selection.Row v a.val) i j)
  (pair : Matrix A₁ A₂ k)
  (origin : pair = (readPairColumn i j different (fun q =>
    Descent.reduce n.place n.actualPrimal v (n.placement.viewed.word v a.val q)) slice).submatrix left right)

include origin in
theorem reindexed_pair_factors :
    ∃ (c : n.place.Aˣ) (h : ∀ p, (W).Row v a.val p → n.place.Aˣ)
      (ref : Config ((W).Row v a.val)),
      (∀ p ∈ (W).retainedAt f v a.val, ∀ u,h p u = 1) ∧
      (∀ p u,n.place.A.subtype (h p u).val =
        book.nativeSlotPart v a p u / book.nativeSlotPart v a p (ref p)) ∧
      let scalar := c * ∏ p : ({i,j}ᶜ : Finset ((W).Positions v)),h p.val (slice p)
      ∀ x y, pair x y = n.place.reduce scalar.val *
        n.place.reduce (h i (left x)).val *
        (readPairColumn i j different (fun q => n.place.reduce (book.bookLift v a q)) slice)
          (left x) (right y) * n.place.reduce (h j (right y)).val := by
  obtain ⟨c,h,ref,kept,ratio,entry⟩ := book.native_book_slice_weighted v a i j different
  refine ⟨c,h,ref,kept,ratio,?_⟩
  intro scalar x y
  exact (congrFun (congrFun origin x) y).trans
    (congrFun (congrFun (entry slice).2 (left x)) (right y))

variable [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]

include origin in
theorem reindexed_pair_matrix :
    ∃ (c : n.place.Aˣ) (h : ∀ p, (W).Row v a.val p → n.place.Aˣ)
      (ref : Config ((W).Row v a.val)),
      (∀ p ∈ (W).retainedAt f v a.val, ∀ u,h p u = 1) ∧
      (∀ p u,n.place.A.subtype (h p u).val =
        book.nativeSlotPart v a p u / book.nativeSlotPart v a p (ref p)) ∧
      let scalar := c * ∏ p : ({i,j}ᶜ : Finset ((W).Positions v)),h p.val (slice p)
      pair = n.place.reduce scalar.val •
        (Matrix.diagonal (fun x => n.place.reduce (h i (left x)).val) *
          (readPairColumn i j different (fun q => n.place.reduce (book.bookLift v a q)) slice).submatrix left right *
          Matrix.diagonal (fun y => n.place.reduce (h j (right y)).val)) := by
  obtain ⟨c,h,ref,kept,ratio,entry⟩ :=
    book.reindexed_pair_factors v a i j different left right slice pair origin
  refine ⟨c,h,ref,kept,ratio,?_⟩
  apply diagonal_entry_factor
  exact entry

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
