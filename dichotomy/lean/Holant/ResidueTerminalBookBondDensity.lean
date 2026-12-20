import Holant.ResidueTerminalBookNonbond

/-! The non-bond dual density has a nonzero scalar over the actual
residue field, without a choice of scalar lift. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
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
  (align : (n.scan.Selection).Row v a.val i ≃ (n.scan.Selection).Row v a.val j)

theorem native_nonbond_residue_density (notBond : ¬T.ready.Bond i j) :
    ∃ (dual : Config ((W).Row v a.val) → k) (scalar : k),scalar ≠ 0 ∧
      Matrix.of (flattenPair i j different («f» := fun _ : Unit => fun z =>
        Descent.reduce n.place n.actualPrimal v ((B).word v a.val z)) align ()) *
      flattenPairDual i j different align dual = scalar •
        (1 : Matrix ((W).Row v a.val i × (W).Row v a.val i)
          ((W).Row v a.val i × (W).Row v a.val i) k) := by
  obtain ⟨dual,⟨c,source⟩,live⟩ := book.native_nonbond_identity v a T i j different align notBond
  let F₀ : Matrix ((W).Row v a.val i × (W).Row v a.val i) (PairRest (D := (W).Row v a.val) i j) n.place.A :=
    fun q z => n.actualPrimal v ((B).word v a.val
      ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z)))
  let G₀ : Matrix (PairRest (D := (W).Row v a.val) i j) ((W).Row v a.val i × (W).Row v a.val i) n.place.A :=
    fun z q => dual ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z))
  have hf : Along n.place (F₀.map n.place.A.subtype) (F₀.map n.place.reduce) := ⟨F₀,rfl,rfl⟩
  have hg : Along n.place (G₀.map n.place.A.subtype) (G₀.map n.place.reduce) := ⟨G₀,rfl,rfl⟩
  obtain ⟨scalar,nz,eq⟩ := identity_density_of_live_trace hf hg source live
  refine ⟨n.place.reduce ∘ dual,scalar,nz,?_⟩
  exact eq

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
