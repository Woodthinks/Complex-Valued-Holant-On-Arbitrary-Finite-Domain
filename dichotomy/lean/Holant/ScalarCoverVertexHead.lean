import Holant.ScalarCoverVertexGeometry
import Holant.ResidueTerminalGeometryShape
import Holant.ScalarBookedData
import Holant.ScalarCoverVertexLetter
import Holant.MachineRegisteredHeadProduct
import Holant.ResidueTerminalMaskSlotAlong

/-! Integral Pauli matrices are selected at the wire head, once per
letter, and used with the reciprocal scale at the other end. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

variable (x : X) (c : (terminalData T G ρ e i₀ z x).C)
  (j : Cut.Used (heads.P ⟨x,c⟩)) (i : (terminalHead model ⟨x,c⟩).U.L.I)

local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "grid₀" => (terminalHead model ⟨x,c⟩).U
local notation "tag₀" => heads.tag ⟨x,c⟩ j
local notation "num₀" => slotNumber (model:=model) ⟨x,c⟩ i
local notation "head₀" => headAt (Many.ends (G x)) c
local notation "point₀" => (⟨(head₀),(tag₀),i⟩ : (W).Point)
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts



open Channel Pauli.Change
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "name₀" => (fun t => heads.pointNameEquiv x pop (c,t) (u (c,t)))
local notation "slots₀" => heads.numberedSlots ⟨x,c⟩

open Oracle.Chart.Weyl Oracle.Chart.Transfer Channel.Filtration.Controlled
local notation "ν₀" => (n₀).place
local notation "Frame₀" => (show Channel.Op ((grid₀).L.T (tag₀) i) from
  (chosen (n₀).placement.slots (point₀)).val)
local notation "cell₀" => (grid₀).L.T (tag₀) i
local notation "action₀" => heads.headAction x c j i pop u
local notation "label₀" => heads.axisLabel x pop u (c,num₀) j.val

def HeadLetter (H : LetterLift (ν₀) (cell₀)) : Prop :=
  H.Represents ((Frame₀) * (action₀) * (Frame₀)ᴴ) ∧
    (¬ (W).hit (phase₀) (point₀) → H = LetterLift.idle (ν₀) (cell₀)) ∧
    ∀ (on : (W).hit (phase₀) (point₀)) (mark : (W).witnessed (point₀)),
      ∃ R : Relay.Label (cell₀) (Ω x),
        Along (ν₀) ((n₀).placement.rowRegister (point₀) mark
          (Fin.cast (heads.pointCount_at ⟨x,c⟩ j i mark on) (label₀))) R ∧
        R *ᵥ flat (H.U.map (ν₀).reduce) = flat (H.U.map (ν₀).reduce)

variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem letterUnit {D K I : Type} [Fintype D] [Field K] {p : ℕ} [CharP K p]
    [DecidableEq I] (A : I → Type) [∀ t,Fintype (A t)] [∀ t,Nonempty (A t)]
    (e : JointFrame.Word A ↪ D) (t : I) (bound : Fintype.card D < p) :
    (Fintype.card (A t) : K) ≠ 0 := by
  let w : JointFrame.Rest A t := Classical.arbitrary _
  let f (a : A t) := e ((Equiv.piSplitAt t A).symm (a,w))
  have inj : Function.Injective f := by
    intro a b h
    have eq := congrArg (Equiv.piSplitAt t A) (e.injective h)
    simpa using congrArg Prod.fst eq
  intro zero
  exact ((Fintype.card_le_of_injective f inj).trans_lt bound).not_ge
    (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))

include large in
theorem headLetter_exists : ∃ H,heads.HeadLetter x c j i pop u H := by
  by_cases on : (W).hit (phase₀) (point₀)
  · let mark := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (point₀) on
    let r := Fin.cast (heads.pointCount_at ⟨x,c⟩ j i mark on) (label₀)
    let R := (n₀).placement.rowRegister (point₀) mark r
    have listed (a b : (cell₀) × (cell₀)) : R a b ∈ (ν₀).A := by
      by_cases hz : R a b = 0
      · simp [hz]
      · have hm := (n₀).placement.rowRegister_entry (point₀) mark r a b
        have hv := (n₀).conditions.extraUnits _ (.inr (.inr (.inr (.inl hm)))) hz
        exact ((ν₀).A.valuation_le_one_iff _).mp hv.le
    have unit : (Fintype.card (cell₀) : Ω x) ≠ 0 :=
      letterUnit ((grid₀).L.T (tag₀))
        (ReplayOp.PartialGrid.slot ((n₀).placement.plan.loc c) (tag₀)) i large
    have act : (action₀) = ((n₀).placement.packet (point₀) mark).T.U r :=
      heads.axisAction_active x c j i (label₀) on mark
    obtain ⟨H,rep,data⟩ := LetterLift.exists_axis (ν:=(ν₀)) (D:=(cell₀))
      ((n₀).placement.packet (point₀) mark).T (chosen (n₀).placement.slots (point₀))
      r (action₀) act unit listed
    exact ⟨H,rep,fun off => (off on).elim,fun _ _ => data⟩
  · have act : (action₀) = 1 := heads.axisAction_blank x c j i (label₀) on
    exact ⟨LetterLift.idle (ν₀) (cell₀),LetterLift.idle_frame (D:=(cell₀))
      (chosen (n₀).placement.slots (point₀)) _ act,fun _ => rfl,fun h => (on h).elim⟩

end Holant.Oracle.Modular.TerminalProjectors
