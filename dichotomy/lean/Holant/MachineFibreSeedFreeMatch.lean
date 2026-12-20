import Holant.MachineFibreSeedFreeCoordinates
import Holant.MachineFibreSeedPhysicalPair
import Holant.MachineFibreSeedFree

/-! Physical free positions and the line detector use the same unpaired set. -/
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

local notation "atAxis" => (fun z : (W).Positions v => physicalAxis heads joint t q z.1 z.2)

omit [(x : X) → Fintype (J x)] in
theorem shapeBond_not_unit (k l : Axis (D := D) t) (h : k ≠ l)
    (align : Letter (D := D) t k ≃ Letter (D := D) t l) (test : shapeBond heads joint t k l h align q) :
    Fintype.card (Letter (D := D) t k) ≠ 1 := by
  intro one
  apply test.1
  rw [Matrix.trace_one,one,Nat.cast_one]


abbrev free_iff
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a)
    (i : (W).Positions v) :=
  Seed.free_by_coordinates (D := Letter (D := D) t) (C := (W).Row v a)
    atAxis (physicalAxis_injective heads joint t q)
    (physicalAxisLetter heads joint t q a labels large)
    (physicalRowEquiv heads joint t q a labels large)
    (physicalRowEquiv_axis heads joint t q a labels large)
    (physicalRowEquiv_restRead heads joint t q a labels large)
    (physicalAxis_absent_subsingleton heads joint t q a labels large)
    (fun k l h a' => shapeBond heads joint t k l h a' q)
    (shapeBond_not_unit heads joint t q)
    (fun b : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a => b.ready)
    (shapeBond_iff_physical heads joint t q book a labels large live) R₀ i

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
