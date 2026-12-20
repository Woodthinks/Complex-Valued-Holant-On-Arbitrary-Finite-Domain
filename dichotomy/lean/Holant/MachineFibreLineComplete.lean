import Holant.MachineFibreLineEncoding
import Holant.MachineFibreBookedCount
import Holant.MachineFibreLinePanel

/-! Assembly of the marked point panel from numerical seed tests and registered transition readings. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "visit₀" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "f₀" => heads.bookInput book x
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "plain₀" => (fun q : (W₀).Formal => ((model x).playback.frame (model x).gauge q.1).routeSpin)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint


open Oracle.Transfer Channel.Filtration.Controlled Pauli.Route
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "n₁" => (model x).model
local notation "w₁" => (n₁).scan.Selection
local notation "ν₁" => (n₁).place
local notation "φ₁" => (θ x).toRingHom
local notation "pin₁" => Many.ends (G x)
local notation "phase₁" => (n₁).scan.r.updated (n₁).scan.adjusted (n₁).phase
local notation "grid₁" => (model x).playback
local notation "charts₁" => Pauli.Sites.Selection.packets (n₁).placement.charts
local notation "phys₁" => (PhysicalLines charts₁)
local notation "enc₁" => (heads.encodePoint x)
local notation "frame₁" => ((grid₁).frame (model x).gauge)
local notation "pLine₁" => (fun u : (w₁).Point =>
  LineList (ν₁) (φ₁) ((frame₁) u.1).routeSpin ((enc₁) u).1.2 ((phys₁) u)
    (heads.lineAt x ((enc₁) u)))

local notation "active₁" => (fun u : visit₀ => heads.visitOccupied live₀ u ∧ pure₀ u)
local notation "req₁" => (heads.physicalVisitRequest x)
local notation "hit₁" => ((w₁).hit f₀)
local notation "pair₁" => (fun a b => (w₁).localBond f₀ a b)
local notation "physKey₁" => (fun (v : Fin (G x).vertices) (a : (w₁).LabelsAt v)
    (i j : (w₁).Positions v) => req₁ ((w₁).point v a i) a j)

local notation "seed₁" => (heads.pointFreeSeed live₀ pure₀)
local notation "step₁" => (heads.pointStep live₀ pure₀)
local notation "reach₁" => (fun x => Oracle.Propagation.closure (seed₁ x) (step₁ x))
local notation "key₁" => (fun (q : visit₀) (h : active₁ q) => selected ⟨q,h⟩)
variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]

local notation "chosen₁" => (heads.VisitPure live₀ pure₀)
local notation "selected₁" => Keys (fun q : chosen₁ => code q.val)
    (l.pull (fun q => q.val.origin)) selected

theorem marked_panel_of_seed_tests (large : ∀ x,d ^ 2 < p x)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live₀) (bondRead : Tests code pure₀) (selectedRead : selected₁)
    (seedTests : heads.SeedLabelTests joint) (seedCopies : heads.SeedLabelsExist joint)
    (read : ∀ x,heads.TrialLineRead joint book selected x) : Nonempty heads.MarkedPointPanel := by
  have reach := heads.booked_reach joint book large
  exact heads.linePanel joint selected data ops arity liveRead bondRead selectedRead seedTests seedCopies
    (heads.local_line_transport joint book selected (heads.booked_bond joint book large) read)
    (heads.markedAddress_reached live₀ pure₀ reach.1 reach.2)

end Holant.Oracle.Modular.TerminalProjectors
