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
private theorem nonzero_reindexed {A B K : Type} [Zero K] (g : B → K) (e : A ≃ B)
    (live : g ≠ 0) : g ∘ e ≠ 0 := by
  intro zero
  apply live
  funext x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact congrFun zero y

include live in
omit [(x : X) → Fintype (J x)] in
theorem native_visit_line (physicalAlign : (W).Row v a i ≃ (W).Row v a j) :
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a,
      let E := physicalRowEquiv heads joint t q a labels large
      (Matrix.trace (1 : Matrix ((W).Row v a i) ((W).Row v a i) (J root)) ≠ 1 ∧
        OneLine (Matrix.of (Oracle.Chart.Weyl.flattenPair (A := (W).Row v a)
          (K := fun _ : Unit => J root) i j different
          (f := fun _ : Unit => nativeKet heads joint t q ∘ E) physicalAlign ()))) ↔ R₀.ready.Bond i j := by
  intro R₀
  let E := physicalRowEquiv heads joint t q a labels large
  have gLive := nonzero_reindexed (nativeKet heads joint t q) E (nativeKet_live heads joint t q live)
  let occupied : Pauli.Sites.Selection.Plan.Viewed.Occupied W ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original) v := ⟨a,(heads.visit_compressed_live_iff_physical joint book request a labels).mp live⟩
  exact heads.trial_gauged_line_bond joint book root v occupied R₀ i j different
    physicalAlign (nativeKet heads joint t q ∘ E) large
    (nativeKet_physical_coordinates heads joint t q a labels large) gLive


end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
