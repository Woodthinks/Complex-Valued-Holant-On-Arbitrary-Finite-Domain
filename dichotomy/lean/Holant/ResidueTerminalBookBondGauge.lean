import Holant.ResidueTerminalBookBond
import Holant.ResidueTerminalBookBondDensity
import Holant.MachineRoutePhysicalBondGauge
import Holant.MachineRouteShapeTrace

/-! The real occupied native row supplies both sides of the searched
one-line bond test over the common residue extension. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k J₀ : Type} [Field k] [Field J₀] {b : ℕ}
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
  (θ : J₀ →+* k) (g : Config ((n.scan.Selection).Row v a.val) → J₀)
  (U V : ∀ t,Matrix ((n.scan.Selection).Row v a.val t) ((n.scan.Selection).Row v a.val t) k)
  (scale : k) (scaleLive : scale ≠ 0)
  (uv : ∀ t,U t * V t = 1) (vu : ∀ t,V t * U t = 1)
  (change : θ ∘ g = scale • (kron U *ᵥ
    fun z => Descent.reduce n.place n.actualPrimal v ((n.placement.viewed).word v a.val z)))
  (live : g ≠ 0) {p : ℕ} [CharP J₀ p] (large : Fintype.card D < p)

private theorem change_one {A K' : Type} [Field K'] {P : Matrix A A K'}
    {s u : DecidableEq A} (eq : P = @One.one (Matrix A A K') (@Matrix.one A K' s _ _)) :
    P = @One.one (Matrix A A K') (@Matrix.one A K' u _ _) := by
  cases Subsingleton.elim s u
  exact eq

private theorem change_scaled {A K' : Type} [Field K'] {P : Matrix A A K'} {c : K'}
    {s u : DecidableEq A} (eq : P = c • @One.one (Matrix A A K') (@Matrix.one A K' s _ _)) :
    P = c • @One.one (Matrix A A K') (@Matrix.one A K' u _ _) := by
  cases Subsingleton.elim s u
  exact eq

include scaleLive uv vu change live large in
theorem native_gauged_bond_iff :
    (Matrix.trace (1 : Matrix ((W).Row v a.val i) ((W).Row v a.val i) J₀) ≠ 1 ∧
      OneLine (Matrix.of (flattenPair i j different («f» := fun _ : Unit => g) align ()))) ↔
      T.ready.Bond i j := by
  have bound : Fintype.card ((W).Row v a.val i) < p :=
    (((W).item ⟨v,i.1⟩).L.slot_le (a.val i.1) i.2).trans_lt large
  apply physical_bond_iff_gauged_line i j different align θ
    (fun z => Descent.reduce n.place n.actualPrimal v ((B).word v a.val z)) g U V scale scaleLive (fun t => change_one (uv t)) (fun t => change_one (vu t)) change
    (T.ready.Bond i j) (1 : Matrix ((W).Row v a.val i) ((W).Row v a.val i) J₀)
  · intro bond
    apply (identity_trace_ne_one_iff bound).mpr
    exact bond.1
  · intro h
    exact (identity_trace_ne_one_iff bound).mp h
  · intro bond
    obtain ⟨base,Q,pivot,cut⟩ := book.native_bond_residue_cut v a T i j different align bond
    exact ⟨Q,base,pivot,cut⟩
  · intro _
    exact live
  · intro noBond _
    obtain ⟨u,c,nz,eq⟩ := book.native_nonbond_residue_density v a T i j different align noBond
    exact ⟨u,c,nz,change_scaled eq⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
