import Holant.MachineFibreColumnRequest
import Holant.MachineTerminalChoiceLive

/-! Selection of the entire sector carrier, with the same port values used by the native request. -/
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
local notation "request₀" => (heads.columnRequest bound joint)
local notation "branch₀" => (heads.columnBranch bound joint)
local notation "shapeAt" => (heads.columnShape bound joint)
local notation "ket₀" => (fun (q : A) (s t : ends₀ q) (h : heads.visitOccupied live₀ (req₀ q s t))
    (r : bond₀ (req₀ q s t)) =>
  nativeKet heads joint (shapeAt q s t h r) (branch₀ q s t h r))
local notation "digits₀" => (fun (q : A) (s t : ends₀ q) (h : heads.visitOccupied live₀ (req₀ q s t))
    (r : bond₀ (req₀ q s t)) =>
  visitDigit heads joint (shapeAt q s t h r) (branch₀ q s t h r))

local notation "wire" => (fun (q : A) v i => edge (S (base q)).pin v i)
local notation "names" => (fun (q : A) v i => pick q (wire q v i))
local notation "head" => (fun (q : A) v i => (⟨q,wire q v i⟩ :
  Data.HeadRequest (fun q : A => S (base q))))

omit [(x : X) → Fintype (J x)] in
set_option maxHeartbeats 90000 in
theorem column_sector (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t))
    (z : VisitBranch.Config (D:=D) (shapeAt q s t h r)) :
    ∃ a : ∀ i : (S (base q)).I (at₀ q s),
      SectorCarrier ((joint₀).sectors.size (head q (at₀ q s) i) (names q (at₀ q s) i)),
      (S (base q)).terminalSectorTable (algebraMap (K (base q)) (J (base q)))
        (fun e => (joint₀).sectors.U ⟨q,e⟩) (fun e => (joint₀).sectors.V ⟨q,e⟩)
        (pick q) (at₀ q s) a = ket₀ q s t h r z ∧
      ∀ e i,(S (base q)).formalIncidence e = ⟨at₀ q s,i⟩ →
        ((((joint₀).books (names q (at₀ q s) i)).letters
          ⟨head q (at₀ q s) i,actual₀ q (wire q (at₀ q s) i)⟩ (a i))
          ((S (base q)).formalSlot e)).val = digits₀ q s t h r z e := by
  let u := branch₀ q s t h r
  obtain ⟨a,lettersEq,read⟩ := visit_carrier_digits heads joint (shapeAt q s t h r) u z
  refine ⟨a,?_,read⟩
  have packed := @Data.terminalChoiceValue_on_carriers A D _ code (S ∘ base) (fun q => J (base q))
      (fun q => inferInstanceAs (Field (J (base q)))) (fun q => inferInstanceAs (Algebra (K (base q)) (J (base q))))
      (l.pull base) d (heads.activeProjectors bound joint).P (joint₀).sectors pick q (at₀ q s) a
  exact packed.symm.trans (congrArg
    (@Data.terminalChoiceVertexValue A D _ code (S ∘ base) (fun q => J (base q))
      (fun q => inferInstanceAs (Field (J (base q)))) (fun q => inferInstanceAs (Algebra (K (base q)) (J (base q))))
      (l.pull base) d (heads.activeProjectors bound joint).P (joint₀).sectors pick q (at₀ q s)) lettersEq.symm)

end Holant.Oracle.Modular.TerminalProjectors
