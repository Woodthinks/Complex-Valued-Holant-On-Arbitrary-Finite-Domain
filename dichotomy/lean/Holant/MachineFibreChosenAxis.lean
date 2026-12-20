import Holant.SharedTheorem
import Holant.MachineFibreChosenSectorBond
import Holant.MachineFibreBookedRouting
import Holant.MachineFibreMaskVisit

/-! One physical realization of a selected pair in the registered path. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Oracle.Transfer
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "guide₀" => (heads.pointGuide live₀ bond₀)
local notation "input₀" => (heads.bookInput book)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))
local notation "edge₀" => (fun q : A => heads.choiceEdge (base q) (pick q) (input₀ (base q)))
local notation "hit₀" => (fun q : A => heads.choiceHit (base q) (pick q) (input₀ (base q)))

open Channel.Filtration.Physical Oracle.Chart.Transfer
variable (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (step : heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
local notation "site₀" => (heads.choiceSite bound joint selected)
local notation "visits₀" => (heads.bookedVisits bound joint book square selected step)
local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))
local notation "occupied₀" => (heads.active_occupied bound joint book square)
variable (sector₀ : heads.ChoiceSectors bound joint book)
local notation "W₀" => (fun q : A => (model (base q)).model.scan.Selection)
local notation "pos₀" => (fun q : A => siteEnd (model:=model) (base q))
local notation "B₀" => (fun q : A => (model (base q)).model.placement.viewed)
local notation "sheet₀" => (fun q : A => fun _ : Fin (G (base q)).edges => Equiv.refl Unit)
local notation "number₀" => (fun q : A => terminalAxisNumber (model:=model) (base q))
local notation "at₀" => (fun (q : A) (s : ends₀ q) => ((S (base q)).formalIncidence s).1)
open Oracle.Chart.Transfer Oracle.Tour Pauli.Route
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "field₀" => (fun q : A => (θ (base q)).toRingHom)
local notation "occ₀" => (fun q : A => (sector₀ q).occupation)
local notation "T₀" => (fun q : A => (sector₀ q).blocks)
local notation "ν₀" => (fun q : A => (model (base q)).model.place)
local notation "axis₀" => (fun (q : A) e =>
  (⟨(B₀ q).axisMaskU (occ₀ q) (model (base q)).gauge e,
     (B₀ q).axisMaskV (occ₀ q) (model (base q)).gauge e⟩ :
    AxisFrame D ((B₀ q).axisCarrier (occ₀ q) e) (Ω (base q))))
local notation "project₀" => (fun (q : A) s =>
  (((visits₀ q).sector s).submatrix (num).symm (num).symm).map (field₀ q))
local notation "entry₀" => (fun (q : A) s t => (unnumberTransfer num ((visits₀ q).transfer s t)).map (field₀ q))
local notation "pin₀" => (fun q : A => (B₀ q).coverFormalEnd (sheet₀ q) (number₀ q))

def ChosenAxis (q : A) (s t : ends₀ q) (v : Fin (G (base q)).vertices)
    (a j : (W₀ q).Positions v) : Prop :=
  (T₀ q ((),v)).ready.Bond a j ∧
  pin₀ q ⟨((),v),a⟩ = s ∧ Pairing.flip (pin₀ q ⟨((),v),j⟩) = t ∧
  (B₀ q).AxisVisit (sheet₀ q) (occ₀ q) (sector₀ q).compatible (T₀ q) (ν₀ q)
    (axis₀ q) (project₀ q) (entry₀ q) ⟨((),v),a⟩ ⟨((),v),j⟩ s t

set_option maxHeartbeats 200000 in
shared_theorem chosen_axis_of_placement (q : A) (s t : ends₀ q) (v : Fin (G (base q)).vertices)
    (a j : (W₀ q).Positions v)
    (enter : s = pos₀ q v a) (exit : Data.formalFlip t = pos₀ q v j)
    (paired : bond₀ (req₀ q s t))
    (move : (B₀ q).AxisVisit (sheet₀ q) (occ₀ q) (sector₀ q).compatible (T₀ q) (ν₀ q)
      (axis₀ q) (project₀ q) (entry₀ q) ⟨((),v),a⟩ ⟨((),v),j⟩ s t) :=
  show heads.ChosenAxis bound joint book square selected step sector₀ q s t v a j from by
    unfold ChosenAxis
    with_unfolding_all
      exact ⟨heads.chosen_sector_bond bound joint book square sector₀ q v a j s t enter exit paired,
         (terminalAxisNumber_end (model:=model) (base q) (sheet₀ q) ⟨((),v),a⟩).trans enter.symm,
         (congrArg Pairing.flip
           ((terminalAxisNumber_end (model:=model) (base q) (sheet₀ q) ⟨((),v),j⟩).trans exit.symm)).trans
           (Pairing.flip_flip _),move⟩

end Holant.Oracle.Modular.TerminalProjectors
