import Holant.MachineFibreSeedLetterRaw

/-! The extended field observes the same padded sector entries. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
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
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed
local notation "pin" => (Many.ends (G root))

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))


omit [(x : X) → Fintype (J x)] in
theorem physical_branch_entries (word : Pauli.Change.Config ((W).Row v a))
    (i : Holant.Oracle.Modular.ports (G root) v) (b : D) :
    let r := heads.visitPortHead q.val.val i
    let k := letters heads joint t q (physicalRowEquiv heads joint t q a labels large word) i
    let z := Slot.Array.group ((W).grids v) a word i
    θ root (joint.sectors.paddedU r ((request).labels i) b k) =
      heads.physicalPortSearchedU joint root v a i large b z ∧
    θ root (joint.sectors.paddedV r ((request).labels i) k b) =
      heads.physicalPortSearchedV joint root v a i large z b := by
  have raw := physical_branch_sectors heads joint t q a labels large word i b
  dsimp only at raw
  dsimp only
  simp only [letters,Aligned.dynamicDigit,SeedBranch.word]
  simp only [physicalPortSearchedU,physicalPortSearchedV]
  constructor
  · apply congrArg (θ root)
    simpa only [visitPortHead,localHead,id_eq] using! raw.1
  · apply congrArg (θ root)
    simpa only [visitPortHead,localHead,id_eq] using! raw.2

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
