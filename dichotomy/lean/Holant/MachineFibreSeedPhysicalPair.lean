import Holant.MachineFibreSeedNativeLine
import Holant.MachineFibreSeedCoordinates
import Holant.MachineRegisteredTrialGaugeLine
import Holant.MachineRegisteredTrialShapeReindex
import Holant.ResidueTerminalPhysicalLiveMatch

/-! The numerical two-position test reads any ordered pair, including positions away from the source. -/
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

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
attribute [local instance] VisitBranch.letterNonempty
variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))
  (i j : ((model ((q.val.val.val).origin)).model.scan.Selection).Positions ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (different : i ≠ j)
local notation "location" => (fun z : (W).Positions v => physicalAxis heads joint t q z.1 z.2)

omit [(x : X) → Fintype (J x)] in
set_option maxHeartbeats 42000 in
theorem shapeBond_iff_line (u w : Axis (D := D) t) (other : u ≠ w)
    (first : (W).Row v a i ≃ Letter (D := D) t u)
    (second : (W).Row v a j ≃ Letter (D := D) t w)
    (h1 : ∀ z,physicalRowEquiv heads joint t q a labels large z u = first (z i))
    (h2 : ∀ z,physicalRowEquiv heads joint t q a labels large z w = second (z j))
    (rest : ∀ x y : Pauli.Change.Config ((W).Row v a),(∀ k,k ≠ i → k ≠ j → x k = y k) →
      ∀ k,k ≠ u → k ≠ w →
        physicalRowEquiv heads joint t q a labels large x k = physicalRowEquiv heads joint t q a labels large y k)
    (align : Letter (D := D) t u ≃ Letter (D := D) t w) :
    let E := physicalRowEquiv heads joint t q a labels large
    let physicalAlign := first.trans (align.trans second.symm)
    shapeBond heads joint t u w other align q ↔
      (Matrix.trace (1 : Matrix ((W).Row v a i) ((W).Row v a i) (J root)) ≠ 1 ∧
        OneLine (Matrix.of (Oracle.Chart.Weyl.flattenPair (A := (W).Row v a)
          (K := fun _ : Unit => J root) i j different
          (f := fun _ : Unit => nativeKet heads joint t q ∘ E) physicalAlign ()))) := by
  exact Oracle.Chart.Weyl.reindex_shape_line (A := (W).Row v a) (B := Letter (D := D) t)
    i j different u w other first second (physicalRowEquiv heads joint t q a labels large)
    h1 h2 rest align (nativeKet heads joint t q)

include labels large live different in
omit [(x : X) → Fintype (J x)] in
set_option maxHeartbeats 45000 in
theorem shapeBond_iff_physical (u w : Axis (D := D) t) (other : u ≠ w)
    (first : (W).Row v a i ≃ Letter (D := D) t u)
    (second : (W).Row v a j ≃ Letter (D := D) t w)
    (h1 : ∀ z,physicalRowEquiv heads joint t q a labels large z u = first (z i))
    (h2 : ∀ z,physicalRowEquiv heads joint t q a labels large z w = second (z j))
    (rest : ∀ x y : Pauli.Change.Config ((W).Row v a),(∀ k,k ≠ i → k ≠ j → x k = y k) →
      ∀ k,k ≠ u → k ≠ w →
        physicalRowEquiv heads joint t q a labels large x k = physicalRowEquiv heads joint t q a labels large y k)
    (align : Letter (D := D) t u ≃ Letter (D := D) t w) :
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a,
      shapeBond heads joint t u w other align q ↔ R₀.ready.Bond i j :=
  fun R₀ => Iff.trans
    (shapeBond_iff_line heads joint t q a labels large i j different u w other first second
      h1 h2 rest align)
    (native_visit_line heads joint t q book a labels large live i j different
      (first.trans (align.trans second.symm)) R₀)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
