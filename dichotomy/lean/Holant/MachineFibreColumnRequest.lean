import Holant.MachineFibreVisitMotion
import Holant.MachineFibreChosenVisit
import Holant.ResidueTerminalVisitFullKeys
import Holant.ResidueTerminalVisitNumericalBond
import Holant.ScalarCoverChoiceActive

/-! The fixed shape of the actual paired request retains both endpoint digits. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)

open Oracle.Transfer
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))


open Oracle.Chart.Weyl VisitBranch Channel.Filtration.Physical
local notation "at₀" => (fun (q : A) (s : ends₀ q) => ((S (base q)).formalIncidence s).1)

abbrev columnRequest (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t)) :
    heads.VisitPure live₀ bond₀ := ⟨req₀ q s t,h,r⟩

abbrev columnShape (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t)) :=
  heads.pureFullShape joint bond₀ (heads.columnRequest bound joint q s t h r)

abbrev columnBranch (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t)) :
    VisitBranch.Input heads joint (heads.columnShape bound joint q s t h r) :=
  ⟨heads.pureActiveLive joint bond₀ (heads.columnRequest bound joint q s t h r),rfl⟩

end Holant.Oracle.Modular.TerminalProjectors
