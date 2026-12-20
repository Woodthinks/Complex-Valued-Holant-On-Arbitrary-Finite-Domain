import Holant.ResidueTerminalBookFlatDensity
import Holant.ResidueTerminalBookNorm
import Holant.MachineRouteSlotWeightedDensity
import Holant.MachineRouteIdentityDensity

/-! The primal and dual of an actual occupied book row produce the
same-place non-bond identity density with live residue trace. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem density_eq_congr {A : Type} {M : Matrix A A ℂ} {c : ℂ}
    {s t : DecidableEq A} (h : M = c • @One.one (Matrix A A ℂ) (@Matrix.one A ℂ s _ _)) :
    M = c • @One.one (Matrix A A ℂ) (@Matrix.one A ℂ t _ _) := by
  cases Subsingleton.elim s t
  exact h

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

set_option maxHeartbeats 1300000 in
/-- Matrices are taken from the real native table and its explicit
integral dual, in the very coordinates used by the route query. -/
theorem native_nonbond_identity (notBond : ¬T.ready.Bond i j) :
    ∃ dual : Config ((W).Row v a.val) → n.place.A,
      let primal : Config ((W).Row v a.val) → n.place.A :=
        fun z => n.actualPrimal v ((B).word v a.val z)
      let F₀ : Matrix ((W).Row v a.val i × (W).Row v a.val i)
          (PairRest (D := (W).Row v a.val) i j) n.place.A := fun q z =>
        primal ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z))
      let G₀ : Matrix (PairRest (D := (W).Row v a.val) i j)
          ((W).Row v a.val i × (W).Row v a.val i) n.place.A := fun z q =>
        dual ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z))
      (∃ c : ℂ,(F₀.map n.place.A.subtype) * (G₀.map n.place.A.subtype) = c • 1) ∧
      ((F₀.map n.place.reduce) * (G₀.map n.place.reduce)).trace ≠ 0 := by
  obtain ⟨dual,⟨c,h,primal,dualEq⟩,source,live⟩ := book.native_primal_dual v a
  obtain ⟨scalar,_,identity⟩ := book.book_flat_product_density v a T i j different align notBond
  let u (p : (W).Positions v) (z : (W).Row v a.val p) : ℂˣ := Units.map n.place.A.subtype (h p z)
  let cc : ℂˣ := Units.map n.place.A.subtype c
  let g : Config ((W).Row v a.val) → ℂ := (book.table v).g a
  have sourcePrimal (z : Config ((W).Row v a.val)) :
      n.place.A.subtype (n.actualPrimal v ((B).word v a.val z)) = slotWeighted u cc g z := by
    rw [primal,map_mul,book.bookLift_complex]
    simp [slotWeighted,u,cc,g,map_mul,map_prod]
  have sourceDual (z : Config ((W).Row v a.val)) :
      n.place.A.subtype (dual z) = slotWeightedDual u cc (fun z => star (g z)) z := by
    rw [dualEq,map_mul,book.starBookLift_complex]
    simp [slotWeightedDual,u,cc,g,map_mul,map_prod]
  have initial : Matrix.of (flattenPair i j different («f» := fun _ : Unit => g) align ()) *
      flattenPairDual i j different align (fun z => star (g z)) = scalar • 1 := by
    exact identity
  have weighted := slotWeighted_identity_density i j different align u cc g (fun z => star (g z)) scalar (density_eq_congr initial)
  refine ⟨dual,?_,?_⟩
  · refine ⟨scalar,?_⟩
    have wt : _ = scalar • (1 : Matrix ((W).Row v a.val i × (W).Row v a.val i) ((W).Row v a.val i × (W).Row v a.val i) ℂ) := density_eq_congr weighted
    refine Eq.trans ?_ wt
    refine congrArg₂ (· * ·) ?_ ?_
    · ext q z
      exact sourcePrimal _
    · ext z q
      exact sourceDual _
  · have pair := flattenPair_trace_pairing i j different align
      (fun z => n.place.reduce (n.actualPrimal v ((B).word v a.val z)))
      (fun z => n.place.reduce (dual z))
    have pairLive : (∑ z,n.place.reduce (n.actualPrimal v ((B).word v a.val z)) *
        n.place.reduce (dual z)) ≠ 0 := by
      simpa [map_sum,map_mul] using live
    exact pair ▸ pairLive

theorem native_nonbond_not_oneLine (notBond : ¬T.ready.Bond i j)
    (dimension : 1 < Fintype.card ((W).Row v a.val i)) :
    ¬OneLine (Matrix.of (flattenPair i j different
      («f» := fun _ : Unit => fun z => n.place.reduce (n.actualPrimal v ((B).word v a.val z))) align ())) := by
  obtain ⟨dual,⟨c,source⟩,live⟩ := book.native_nonbond_identity v a T i j different align notBond
  let F₀ : Matrix ((W).Row v a.val i × (W).Row v a.val i) (PairRest (D := (W).Row v a.val) i j) n.place.A :=
    fun q z => n.actualPrimal v ((B).word v a.val
      ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z)))
  let G₀ : Matrix (PairRest (D := (W).Row v a.val) i j) ((W).Row v a.val i × (W).Row v a.val i) n.place.A :=
    fun z q => dual ((pairWord (D := (W).Row v a.val) i j different).symm ((q.1,align q.2),z))
  have hf : Along n.place (F₀.map n.place.A.subtype) (F₀.map n.place.reduce) := ⟨F₀,rfl,rfl⟩
  have hg : Along n.place (G₀.map n.place.A.subtype) (G₀.map n.place.reduce) := ⟨G₀,rfl,rfl⟩
  exact not_oneLine_of_identity_density hf hg source live dimension

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
