import Holant.ResidueTerminalRowProductGauge
import Holant.ResidueTerminalBookBondGauge

/-! The true physical row suffices to compare an arbitrary reindexed
native ket with the bond test of an occupied slot pair. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

variable (book : ∀ x,NormalBook (model x).model) (x : X)
local notation "W" => (model x).model.scan.Selection
local notation "pin" => Many.ends (G x)

omit [(x : X) → Fintype (J x)] in
theorem trial_gauged_line_bond (v : Fin (G x).vertices)
    (a : Pauli.Sites.Selection.Plan.Viewed.Occupied W
      ((model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original) v)
    (B : Pauli.Sites.Selection.Plan.Viewed.Block
      (A := (model x).model.scan.diagonal) (F := (model x).model.placement.slots)
      (f := ((model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original)) v a.val)
    (i j : (W).Positions v) (different : i ≠ j) (align : (W).Row v a.val i ≃ (W).Row v a.val j)
    (g : Pauli.Change.Config ((W).Row v a.val) → J x) (large : d^2 < p x)
    (read : ∀ z,θ x (g z) =
      portCompress (fun t => dual pin v t)
        (fun t => heads.physicalPortSearchedU joint x v a.val t large)
        (fun t => heads.physicalPortSearchedV joint x v a.val t large)
        (algebraMap (K x) (Ω x) ∘ (S x).table v)
        (Slot.Array.group ((W).grids v) a.val z)) (live : g ≠ 0) :
    (Matrix.trace (1 : Matrix ((W).Row v a.val i) ((W).Row v a.val i) (J x)) ≠ 1 ∧
      OneLine (Matrix.of (Oracle.Chart.Weyl.flattenPair (A := (W).Row v a.val)
        (K := fun _ : Unit => J x) i j different (f := fun _ : Unit => g) align ()))) ↔
      B.ready.Bond i j := by
  exact (heads.physical_row_product_gauge joint x v a.val large).elim fun c hc =>
    hc.elim fun H hH => hH.elim fun H' h =>
      (book x).native_gauged_bond_iff v a B i j different align (θ x).toRingHom
        g H H' c h.1 h.2.1 h.2.2.1 ((funext read).trans h.2.2.2.1) live
        ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt large)

end Holant.Oracle.Modular.TerminalProjectors
