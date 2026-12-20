import Holant.ResidueTerminalUnitProduct
import Holant.ResidueTerminalBookBondInvertible
import Holant.MachineRouteWeightedPair

/-! The actual native bond slice is obtained from the book slice by
invertible weights on each end and one invertible spectator scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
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
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

set_option maxHeartbeats 920000 in
theorem bond_native_slice_invertible (bond : T.ready.Bond i j) :
    ∃ (z : PairRest (D := (W).Row v a.val) i j)
      (R : Matrix ((W).Row v a.val j) ((W).Row v a.val i) k),
      let A : Matrix ((W).Row v a.val i) ((W).Row v a.val j) k :=
        readPairColumn i j different (fun q => Descent.reduce n.place n.actualPrimal v ((B).word v a.val q)) z
      A * R = 1 ∧ R * A = 1 := by
  obtain ⟨z,R,pair⟩ := book.bond_book_slice_invertible v a T i j different bond
  obtain ⟨c,h,native,_⟩ := book.native_slot_factors_reduce v a
  let C : kˣ := c * ∏ p : ({i,j}ᶜ : Finset ((W).Positions v)),h p.val (z p)
  let M : Matrix ((W).Row v a.val i) ((W).Row v a.val j) k := fun x y =>
    n.place.reduce (book.bookLift v a
      ((pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z)))
  have shape : readPairColumn i j different
      (fun q => Descent.reduce n.place n.actualPrimal v ((B).word v a.val q)) z =
        slotWeightedPair M (h i) (h j) C := by
    ext x y
    let q := (pairWord (D := (W).Row v a.val) i j different).symm ((x,y),z)
    obtain ⟨qi,qj,qrest⟩ := pairWord_coordinates (D := (W).Row v a.val) i j different x y z
    have factor : (∏ p,h p (q p)) = h i x * h j y *
        ∏ p : ({i,j}ᶜ : Finset ((W).Positions v)),h p.val (z p) := by
      rw [← Finset.prod_mul_prod_compl {i,j} (fun p => h p (q p)),
        Finset.prod_insert (by simpa using different),Finset.prod_singleton,← Finset.prod_coe_sort]
      unfold q
      rw [qi,qj]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [qrest p]
    change Descent.reduce n.place n.actualPrimal v ((B).word v a.val q) = _
    have values := congrArg (fun t : kˣ => (t : k)) factor
    simp only [Units.val_mul,Oracle.Modular.unit_prod_val] at values
    rw [native q,values]
    simp only [slotWeightedPair,C,M,Units.val_mul,Oracle.Modular.unit_prod_val]
    unfold q
    ring
  obtain ⟨N,hN⟩ := slotWeightedPair_inverse M R pair (h i) (h j) C
  exact ⟨z,N,by rw [shape]; exact hN⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
