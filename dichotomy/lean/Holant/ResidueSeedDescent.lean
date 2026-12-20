import Holant.ResidueSeedCover
import Holant.ResidueSeedNative
import Holant.ResidueIntrinsicReadout
import Holant.MachineRegisteredSeedFixed
import Holant.MachineFibreSeedExpandedGauge

/-! Every physical line has a representative in the chosen finite
extension, with the projected-line test verified on the searched row. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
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
local notation "line₀" => (fun (i : (W).Positions v) (P' : Relay.Label (urow i) (Ω root)) =>
  let U := (rowFrame (n₀).placement.slots v a i).val
  ∃ P : Relay.Label (urow i) ℂ,Pauli.Sites.Selection.Lines charts₀ ((W).point v a i) P ∧
    Along (n₀).place (between U Uᴴ * P * between Uᴴ U) P')

variable [∀ x,IsAlgClosed (Ω x)]
  {J₀ : X → Type} [∀ x,Field (J₀ x)] [∀ x,Fintype (J₀ x)]
  [∀ x,Algebra (K x) (J₀ x)] [∀ x,Algebra (J₀ x) (J x)]
  [∀ x,IsScalarTower (K x) (J₀ x) (J x)] [∀ x,Algebra (J₀ x) (Ω x)]
  (deg : ∀ x,((Fintype.card D) ^ 2).factorial ∣ Module.finrank (J₀ x) (J x))
  (fixed : joint.FixedOver (fun w => Fintype.card (J₀ w.1)))

variable (i : ((model ((q.val.val.val).origin)).model.scan.Selection).Positions
    (((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)

set_option maxHeartbeats 1300000 in
abbrev physical_descended
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal)
      (F := (n₀).placement.slots) (f := bookinput) v a)
    (hf : R₀.ready.Free i)
    {U V : ∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω root)}
    (g : Seed.Gauge primal (fun y => θ root (nativeKet heads joint t q y)) R₀.ready.Free
      (free heads joint t q) (physicalAxisEmbedding heads joint t q)
      (physicalAxisLetter heads joint t q a labels (large root))
      (physicalRowEquiv heads joint t q a labels (large root)) U V)
    (P : Relay.Label (urow i) ℂ) (R' : Relay.Label (urow i) (Ω root))
    (hp : Pauli.Sites.Selection.Lines charts₀ ((W).point v a i) P)
    (along : let F₀ := (rowFrame (n₀).placement.slots v a i).val
             Along (n₀).place (between F₀ F₀ᴴ * P * between F₀ᴴ F₀) R') :=
  Seed.Gauge.projects_line (θ := (θ root).toRingHom) (f := nativeKet heads joint t q)
    (J₀ := J₀ root) (line := line₀) (P := R') g
    (physical_exact heads joint t q book a small R₀)
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero))
    (nativeKet_lift_fixed heads joint t q fixed) (deg root)
    (fun k _ => VisitBranch.letter_unit (small root) k) hf ⟨P,hp,along⟩

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
