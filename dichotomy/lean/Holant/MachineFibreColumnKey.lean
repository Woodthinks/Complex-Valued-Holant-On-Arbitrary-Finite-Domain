import Holant.MachineFibreColumnSector
import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.MachineFibreColumnExtraction
import Holant.ScalarCoverChoiceCoefficients

/-! Evaluation at the packet key of a native word preserves its coefficient and all registered and pure digits. -/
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
variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)
local notation "filled₀" => (packet.filled (coeff₀))

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A => (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))
local notation "occupied₀" => (heads.active_occupied bound joint book square)
local notation "positive₀" => (fun u : A => (proj₀).booked_layout_positive
  joint₀ books₀ pick actual₀ u large₀ occupied₀)
local notation "design₀" => (heads.activeBondLayout bound joint book square)

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency true in
omit [∀ x,DecidableEq (J x)] in
theorem column_key (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t))
    (v : Fin ((S (base q)).nodes.entries.length))
    (owner : at₀ q s = (S (base q)).nodes.order.symm v)
    (z : VisitBranch.Config (D:=D) (shapeAt q s t h r)) :
    ∃ k : (packet.fibre q).Key v,
      coeff₀ q v k = ket₀ q s t h r z ∧ packet.KeyDigits q v k (digits₀ q s t h r z) := by
  as_shared_lemma =>
    let alg : ∀ q : A,Algebra (S (base q)).K (J (base q)) :=
      fun q => inferInstanceAs (Algebra (K (base q)) (J (base q)))
    kernel_exact apply_raw%
      (@Data.PhysicalLayout.HeadPacketReads.joint_key_for_value
        A D inferInstance code (S ∘ base) (fun q => J (base q))
        (fun q => inferInstanceAs (Field (J (base q))))
        (fun q => inferInstanceAs (Fintype (J (base q))))
        alg (l.pull base) d d d d (proj₀).P (proj₀).guardedSlot)
      joint₀ pick actual₀ design₀
      (fun (u : A) i => Eq.refl ((design₀ u).degree i)) positive₀
      packet q v (at₀ q s) owner (ket₀ q s t h r z) (digits₀ q s t h r z)
      (heads.column_sector bound joint q s t h r z)

end Holant.Oracle.Modular.TerminalProjectors
