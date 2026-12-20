import Holant.MachineFibreSeedMaskCopies
import Holant.MachineFibreSeedRowCopies
import Holant.MachineFibreSeedNumberedCopy
import Holant.MachineFibreSeedPaddedPair
import Holant.ResidueSeedDescent

/-! Realizing every physical Pauli line over the working field. -/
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

private theorem realize_slot {Forms Native Steps Lines : Type}
    {liveP : Forms → Prop} {along : Forms → Native → Prop}
    {lifted : Native → Steps → Prop} {marked : Steps → Prop}
    {left right : Native → Lines → Prop}
    (all : ∀ r,liveP r → ∃ s,along r s)
    (descent : ∀ r s,liveP r → along r s → ∃ u,lifted s u ∧ marked u)
    (numbered : ∀ s u,lifted s u → ∃ y,right s y)
    (read : ∀ s y,left s y ↔ right s y) :
    ∀ r,liveP r → ∃ s y,along r s ∧ left s y :=
  fun r hr => (all r hr).elim fun s rel =>
    (descent r s hr rel).elim fun u data =>
      (numbered s u data.1).elim fun y eq => ⟨s,y,rel,(read s y).mpr eq⟩

private theorem realize_given {Forms Native Steps Lines Matrices : Type}
    {G : Matrices → Matrices → Prop}
    {liveP : Forms → Prop} {along : Forms → Native → Prop}
    {lifted : ∀ U V,G U V → Native → Steps → Prop} {marked : Steps → Prop}
    {left : Native → Lines → Prop} {right : Matrices → Matrices → Native → Lines → Prop}
    {result : Prop}
    (finish : (∀ r,liveP r → ∃ s y,along r s ∧ left s y) → result)
    (all : ∀ r,liveP r → ∃ s,along r s)
    (chosen : ∃ U V,∃ _g : G U V,∀ s y,left s y ↔ right U V s y)
    (descent : ∀ U V,∀ g : G U V,∀ r s,liveP r → along r s → ∃ u,lifted U V g s u ∧ marked u)
    (numbered : ∀ U V,∀ g : G U V,∀ s u,lifted U V g s u → ∃ y,right U V s y) : result :=
  chosen.elim fun U rhs => rhs.elim fun V inner => inner.elim fun g read =>
    finish (realize_slot all (descent U V g) (numbered U V g) read)

private abbrev numbered_seed (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩) :=
  let castE := Equiv.cast (congrArg (Letter (D := D) t)
    ((physicalAxis_eq_source heads joint t q i.1 i.2 start).trans (sourceAxis_constant heads joint t q q)))
  let source := sourceSlot heads joint t q small q
  Oracle.Transfer.numbered_copy (θ root).toRingHom source.U source.V idx (request).start.2 castE.symm

abbrev physical_copies (i : (W).Positions v)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩)
    (R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (n₀).scan.diagonal)
      (F := (n₀).placement.slots) (f := bookinput) v a)
    (hf : R₀.ready.Free i) :=
  realize_given
    (heads.pointLabelsExist_of_mask root v a i ((book root).scaled.hit.mpr
      (((W).retained_iff bookinput v a i).mp (((W).compatibleSet bookinput v a R₀.ready).free i hf)))
      (small root))
    (physical_all heads joint t q a i)
    (nativeKet_padded_pair heads joint t q q book a labels large small live i start R₀)
    (fun _ _ g => physical_descended heads joint t q book a labels large small deg fixed i R₀ hf g)
    (fun _ _ g r => numbered_seed heads joint t q small i start (g.lineMap i r))

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
