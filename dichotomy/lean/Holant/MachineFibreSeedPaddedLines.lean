import Holant.MachineFibreSeedPaddedPair
import Holant.MachineFibreSeedFreeMatch
import Holant.MachineFibreSeedExpandedGauge
import Holant.MachineFibreSeedMaskLine
import Holant.MachineFibreSeedSourceOutput
import Holant.MachineRegisteredSeedGauge

/-! The physical Pauli lines are read on the same padded row gauge as the
intrinsic finite-field seed detector. -/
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

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
attribute [local instance] VisitBranch.letterNonempty
variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (live : heads.visitCompressedLive joint (q.val.val.val))

local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "n₀" => (model root).model
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "urow" => ((W).Row v a)
local notation "bookinput" => ((n₀).scan.r.updated (n₀).scan.adjusted (book root).original)
local notation "primal" => (fun w : Pauli.Change.Config (urow) =>
  Descent.reduce (n₀).place (n₀).actualPrimal v ((n₀).placement.viewed.word v a w))


private theorem promote_line {Matrices Labels Native Visible : Type}
    {G : Matrices → Matrices → Prop}
    {source : Labels → Prop} {lines : Visible → Prop}
    {along : Visible → Native → Prop} {left : Native → Labels → Prop}
    {right : Matrices → Matrices → Native → Labels → Prop}
    (point : ∀ label,source label ↔ ∃ P R,lines P ∧ along P R ∧ left R label)
    (output : ∃ U V,∃ _g : G U V,∀ R label,left R label ↔ right U V R label) :
    ∃ U V,∃ _g : G U V,∀ label,source label ↔
      ∃ P R,lines P ∧ along P R ∧ right U V R label :=
  output.elim fun U t => t.elim fun V rest => rest.elim fun g eq =>
    ⟨U,V,g,fun label => (point label).trans (exists_congr fun _ => exists_congr fun R =>
      and_congr_right fun _ => and_congr_right fun _ => eq R label)⟩

abbrev nativeKet_padded_lines (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal) (F := (n₀).placement.slots)
      (f := bookinput) v a) (hf : R₀.ready.Free i) :=
  promote_line
    (heads.pointLabel_iff_mask_proj root v a i
      ((book root).scaled.hit.mpr
        (((W).retained_iff bookinput v a i).mp (((W).compatibleSet bookinput v a R₀.ready).free i hf)))
      (small root))
    (nativeKet_padded_pair heads joint t first q book a labels large small live i start R₀)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
