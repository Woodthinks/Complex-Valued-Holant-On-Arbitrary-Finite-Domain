import Holant.ExplicitApplication
import Holant.ResidueTerminalTraceBookCertificate
import Holant.SharedTheorem
import Holant.ResidueTerminalNativeBookChange
import Holant.ResidueTerminalUnitProduct
import Holant.ResidueTerminalTracePairAlong
import Holant.ResidueTerminalNativeBookSlice
import Holant.ResidueTerminalPhysicalLiveMatch
import Holant.ResidueTerminalVisitBranchPure
import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot
import Holant.ResidueTerminalVisitPhysicalPair
import Holant.ResidueTerminalVisitExpandedGauge

/-! The data used to construct a pure numerical key, retained together
with the physical row, selected slice and product gauge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "Z" => (PureInput heads joint t)
local notation "q" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (q z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (q z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
shared_theorem PureKeyTrace.pair_book_factors
    (book : ∀ x,NormalBook (model x).model)
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  apply_raw% ((book (root z)).reindexed_pair_factors)
    (site z) (trace.occupiedRow book z key) trace.stamp.physicalI trace.stamp.physicalJ
    trace.stamp.physicalDifferent (Letter (D := D) t i) (Letter (D := D) t j)
    (fun x : Letter (D := D) t i => trace.stamp.firstLetter.symm x)
    (fun y : Letter (D := D) t j => trace.stamp.secondLetter.symm y)
    trace.stamp.slice trace.stamp.pair trace.stamp.pairOrigin

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
shared_theorem PureKeyTrace.pair_book_matrix
    (book : ∀ x,NormalBook (model x).model)
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  apply_raw% ((book (root z)).reindexed_pair_matrix)
    (site z) (trace.occupiedRow book z key) trace.stamp.physicalI trace.stamp.physicalJ
    trace.stamp.physicalDifferent (Letter (D := D) t i) (Letter (D := D) t j)
    (fun x : Letter (D := D) t i => trace.stamp.firstLetter.symm x)
    (fun y : Letter (D := D) t j => trace.stamp.secondLetter.symm y)
    trace.stamp.slice trace.stamp.pair trace.stamp.pairOrigin
    (inferInstance : (Fintype (Letter (D := D) t i))) (inferInstance : (DecidableEq (Letter (D := D) t i)))
    (inferInstance : (Fintype (Letter (D := D) t j))) (inferInstance : (DecidableEq (Letter (D := D) t j)))

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
