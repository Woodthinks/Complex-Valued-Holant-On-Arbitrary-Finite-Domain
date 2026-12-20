import Holant.ScalarCoverVertexLocal
import Holant.ScalarCoverBookedOperator
import Holant.ScalarCoverBookedOrdinal
import Holant.ScalarCoverBookedPoints

/-! An edge matrix read in the register's actual native order. The
port formula handles both ends and certifies the edge inverse. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "keep₀" => (retained s.occupation (u₀))

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "ν₀" => (model x).model.place

local notation "port₀" => (fun i : Fin ((lo).regArity v) => ((rr).index i).val)
local notation "wire₀" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "name₀" => (fun i => localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x (site₀) i)
local notation "atNumber" => (fun t : (W).Positions (site₀) =>
  slotNumber (model:=model) ((name₀) t.1) (((B).rename ⟨(site₀),t.1⟩).axis t.2))
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "atBlock" => (fun i => heads.localBlockEquiv x (site₀) i ((labels₀) i))

variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

def registerLookup (k : (S x).C × Fin d) : Bool → ℕ → ℕ → Ω x :=
  heads.headLookup x k.1 ⟨choice x k.1,live x k.1⟩ pop u (large x) k.2

def registerLetter (back : Bool) (i : Fin ((lo).regBook.entries.length)) :
    Matrix (Fin ((lo).regDegree i)) (Fin ((lo).regDegree i)) (Ω x) :=
  Matrix.of fun y z =>
    heads.registerLookup choice live x large pop u ((lo).registeredPlace i) back y.val z.val

local notation "P₀" => heads.registerLetter joint book choice live x large occupied pop u
local notation "U₀" => (fun t : (W).Positions (site₀) =>
  heads.portLetter x (site₀) t.1 ((labels₀) t.1) pop u t.2 (large x))
local notation "R₀" => (fun t : (keep₀) => ((U₀) t.val).map (ν₀).reduce)
local notation "move₀" => heads.bookedOperator joint book choice live x large occupied s v square (R₀)

theorem registerLetter_data (j : Fin ((lo).regArity v)) :
    let edge := (wire₀) j
    (P₀) false edge * (P₀) true edge = 1 ∧
    (if ((lo).regAddress v j).2 then ((P₀) true edge)ᵀ else (P₀) false edge) = (move₀) j := by
  let t := (port₀) j
  have number := heads.bookedPoint_place joint book choice live x large occupied s v j
  have label := heads.site_label choice live x (site₀) (labels₀)
    (heads.bookedSector_row book choice live x s (site₀)) t.1
  have value : heads.registerLookup choice live x large pop u ((lo).registeredPlace ((wire₀) j)) =
      heads.headLookup x ((name₀) t.1).2 ((atBlock) t.1) pop u (large x) ((atNumber) t) :=
    (congrArg (heads.registerLookup choice live x large pop u) number).trans
      (congrArg (fun b => heads.headLookup x ((name₀) t.1).2 b pop u (large x)
        ((atNumber) t)) label.symm)
  have direction := congrArg Prod.snd ((rr).ends j).symm
  have side : ((lo).regAddress v j).2 = (Many.ends (G x) ⟨(site₀),t.1⟩).2 :=
    direction
  dsimp only [registerLetter]
  rw [value,side]
  exact heads.portTable_data x (site₀) t.1 ((labels₀) t.1) pop u t.2 (large x) ((rs) j)
    (heads.bookedRegSpin_ordinal joint book choice live x large occupied s v square j)

end Holant.Oracle.Modular.TerminalProjectors
