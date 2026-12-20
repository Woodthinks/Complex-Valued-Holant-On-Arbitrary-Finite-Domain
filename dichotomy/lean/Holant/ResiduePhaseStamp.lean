import Holant.ResiduePhaseStampInput
import Holant.ResiduePhaseStampPacking
import Holant.ResiduePhaseBondAxes
import Holant.ResidueTerminalPairStamp
import Holant.ResidueTerminalVisitBranchPure

/-! Store both ends of a physical pair, the selected pivot and the
rank-one cut.  The common shape fixes which two axes are queried. -/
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
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

section

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)

variable (book : ∀ x,NormalBook (model x).model)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))
  (bond : heads.visitNumericalBond joint (q.val.val.val))

set_option maxHeartbeats 1350000 in
abbrev stamp_in_input (i j : Axis (D := D) t)
    (hi : sourceAxis heads joint t q = i) (hj : targetAxis heads joint t q = j)
    (align : Letter (D := D) t i ≃ Letter (D := D) t j) :=
  pack_at_input heads joint t q large live i j align
    (fun row labels => physical_pair_at heads joint t q book row labels large live bond i j hi hj align)

end

variable (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local notation "Z" => (PureInput heads joint t)
local notation "visitOf" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (visitOf z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (visitOf z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)


variable (first : Input heads joint t)
local notation "i₀₀" => sourceAxis heads joint t first
local notation "j₀₀" => targetAxis heads joint t first

omit [∀ x,Fintype (J x)] in
theorem letters_of_pure (z : Z) :
    Nonempty (Letter (D := D) t (sourceAxis heads joint t z.val) ≃
      Letter (D := D) t (targetAxis heads joint t z.val)) := by
  have known := (numericalBond_at heads joint t z.val).mp z.property.2
  have h := (canonicalBond_at heads joint t z.val _ _ rfl rfl
    (axes_ne heads joint t z.val)).mpr known
  split at h
  · assumption
  exact h.elim

variable (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
  Letter (D := D) t (targetAxis heads joint t first))

def stampRow (z : Z) (a : PhysicalPairStamp heads joint large t first align z)
    (y : Config (D := D) t) : Ω (root z) :=
  Descent.reduce (model (root z)).model.place (model (root z)).model.actualPrimal
    (site z)
    ((model (root z)).model.placement.viewed.word (site z) a.row
      ((physicalRowEquiv heads joint t z.val a.row a.labels (large (root z))).symm y))

/-- Both labels and the selected cut belong to the same visit. -/
abbrev choose_stamp (z : Z) :=
  stamp_in_input heads joint t z.val book (large (root z)) z.property.1 z.property.2
    i₀₀ j₀₀ (sourceAxis_constant heads joint t z.val first)
    (targetAxis_constant heads joint t z.val first) align

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
