import Holant.ResidueTerminalPairedCoordinates
import Holant.ResidueTerminalBookFlatDensity
import Holant.MachineRouteIntegralPairCut
import Holant.MachineRouteBondLine

/-! Every physical bond, including a registered pair, has a one-line
complex book row and the same integral native row. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem oneLine_of_paired {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ p,Fintype (A p)] [∀ p,DecidableEq (A p)] [∀ p,Nonempty (A p)]
    {i j : I} (different : i ≠ j) (align : A i ≃ A j)
    {w g : Config A → ℂ} (Q : Change.Paired w i j) (U : ∀ p, Matrix (A p) (A p) ℂ)
    (shape : ∃ c : ℂ,g = c • (Change.kron U *ᵥ w)) (live : g ≠ 0) :
    OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())) := by
  obtain ⟨base,nz,cut⟩ := paired_coordinates different Q
  exact oneLine_of_pair_cut i j different align U w g Q.W base nz cut shape live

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
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)
  (align : (n.scan.Selection).Row v a.val i ≃ (n.scan.Selection).Row v a.val j)

theorem book_bond_oneLine (bond : T.ready.Bond i j) :
    OneLine (Matrix.of (flattenPair i j different
      («f» := fun _ : Unit => (book.table v).g a) align ())) := by
  obtain ⟨Q⟩ := bond.extract
  let t := T.c
  let κ := (book.table v).κ a
  let U (p : (W).Positions v) := (rowFrame n.placement.slots v a.val p).val
  have tLive : t ≠ 0 := fun z => T.nz (by simp [t,z])
  have κLive : κ ≠ 0 := (book.table v).phase_ne_zero a
  have row : Change.kron U *ᵥ (t • (W).ketAt f v a.val) =
      (t * κ) • (book.table v).g a := by
    rw [Matrix.mulVec_smul]
    funext z
    change t * ket n.placement.slots f v a.val z = (t * κ) * (book.table v).g a z
    rw [(book.table v).form a z]
    ring
  have shape : ∃ c : ℂ,(book.table v).g a = c • (Change.kron U *ᵥ (t • (W).ketAt f v a.val)) := by
    refine ⟨(t * κ)⁻¹,?_⟩
    rw [row,smul_smul,inv_mul_cancel₀ (mul_ne_zero tLive κLive),one_smul]
  have live : (book.table v).g a ≠ 0 := by
    obtain ⟨z,h⟩ := (book.table v).nonzero_row a
    intro zero
    exact h (congrFun zero z)
  exact oneLine_of_paired different align Q U shape live

/-- Native toral units act independently at every physical slot and
therefore preserve the paired one-line cut for every bond. -/
theorem native_bond_oneLine (bond : T.ready.Bond i j) :
    OneLine (Matrix.of (flattenPair i j different
      («f» := fun _ : Unit => fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) align ())) := by
  have line := book.book_bond_oneLine v a T i j different align bond
  obtain ⟨base,Q,pivot,cut⟩ := oneLine_pair_cut i j different align ((book.table v).g a) line
  obtain ⟨c,h,native,_⟩ := book.native_slot_factors v a
  let U (p : (W).Positions v) : Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ :=
    Matrix.diagonal (fun z => n.place.A.subtype (h p z).val)
  let g : Config ((W).Row v a.val) → ℂ :=
    fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)
  have shape : ∃ c' : ℂ,g = c' • (Change.kron U *ᵥ (book.table v).g a) := by
    refine ⟨n.place.A.subtype c.val,?_⟩
    funext z
    unfold g
    rw [native z]
    simp [U,Channel.Filtration.Positive.kron_diagonal,Matrix.mulVec_diagonal,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
  have live : g ≠ 0 := by
    obtain ⟨z,hz⟩ := book.occupied_native_nonzero v a
    intro zero
    apply hz
    have hzero := congrFun zero z
    change n.place.A.subtype (n.actualPrimal v ((B).word v a.val z)) = 0 at hzero
    have integral : n.actualPrimal v ((B).word v a.val z) = 0 :=
      n.place.A.subtype_injective (hzero.trans (map_zero _).symm)
    simp [Descent.reduce,integral]
  exact oneLine_of_pair_cut i j different align U ((book.table v).g a) g Q base pivot cut shape live
/-- The complex and residue flattenings are reductions of one integral
native row. Every physical bond has a live residue pair cut. -/
theorem native_bond_residue_oneLine (bond : T.ready.Bond i j) :
    OneLine (Matrix.of (flattenPair i j different
      («f» := fun _ : Unit => fun z => Descent.reduce n.place n.actualPrimal v ((B).word v a.val z)) align ())) := by
  let F₀ : Matrix ((W).Row v a.val i × (W).Row v a.val i)
      (PairRest (D := (W).Row v a.val) i j) n.place.A := fun q z =>
    n.actualPrimal v ((B).word v a.val
      ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z)))
  have source : OneLine (F₀.map n.place.A.subtype) := by
    exact book.native_bond_oneLine v a T i j different align bond
  have nativeLive : (fun z : Config ((W).Row v a.val) =>
      Descent.reduce n.place n.actualPrimal v ((B).word v a.val z)) ≠ 0 := by
    obtain ⟨z,hz⟩ := book.occupied_native_nonzero v a
    intro zero
    exact hz (congrFun zero z)
  have live : F₀.map n.place.reduce ≠ 0 := by
    exact flatten_pair_nonzero i j different align nativeLive
  have result := oneLine_of_integral i n.place.A.subtype n.place.reduce
    Subtype.val_injective F₀ source live
  exact result

include different align in
theorem native_bond_residue_cut (bond : T.ready.Bond i j) :
    ∃ (base : Config ((W).Row v a.val))
      (Q : Matrix ((W).Row v a.val i) ((W).Row v a.val j) k),
      Q (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val x) * Q (y i) (y j) =
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val y) * Q (x i) (x j) :=
  oneLine_pair_cut i j different align _ (book.native_bond_residue_oneLine v a T i j different align bond)
end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
