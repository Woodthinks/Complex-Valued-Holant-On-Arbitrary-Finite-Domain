import Holant.ResidueTerminalGeometryShape
import Holant.MachineRegisteredPointAction
import Holant.MachineRegisteredFaceMove
import Holant.ScalarCoverPointHolds

/-! Intrinsic action on a numbered head axis. It acts as the identity
if the propagation did not reach the axis, including a witnessed but
unreached cycle. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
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


def axisAction (t : Fin (heads.pointCount x c (num₀) j.val)) :
    Channel.Op ((grid₀).L.T (tag₀) i) :=
  if h : (W).hit (phase₀) (point₀) then
    let mark := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (point₀) h
    ((n₀).placement.packet (point₀) mark).T.U (Fin.cast
      (heads.pointCount_at ⟨x,c⟩ j i mark h) t)
  else 1

variable (t : Fin (heads.pointCount x c (slotNumber (model:=model) ⟨x,c⟩ i) j.val))

theorem axisAction_active (h : (W).hit (phase₀) (point₀)) (mark : (W).witnessed (point₀)) :
    heads.axisAction x c j i t =
      ((n₀).placement.packet (point₀) mark).T.U (Fin.cast
        (heads.pointCount_at ⟨x,c⟩ j i mark h) t) := by
  unfold axisAction
  exact dite_eq_left h

theorem axisAction_blank (h : ¬ (W).hit (phase₀) (point₀)) :
    heads.axisAction x c j i t = 1 := by
  unfold axisAction
  exact dite_eq_right h

theorem axisAction_admits (h : (W).hit (phase₀) (point₀)) (mark : (W).witnessed (point₀)) :
    packetAdmits (charts₀) (point₀) mark (heads.axisAction x c j i t) := by
  rw [heads.axisAction_active x c j i t h mark]
  exact ((n₀).placement.packet (point₀) mark).T.onLine_rep _

private theorem axis_index_transport {Y Z : Type} {n : ℕ} (size : Y → ℕ)
    (action : ∀ y,Fin (size y) → Z) (r : Fin n) {a b : Y} (eq : a = b)
    (ha : n = size a) (hb : n = size b) : action a (Fin.cast ha r) = action b (Fin.cast hb r) := by
  subst b
  rfl

set_option maxHeartbeats 1600000 in
theorem pointAction_axis (o : LineName heads.P heads.pointCount x (c,num₀))
    (sector : Data.TerminalAlphabet.select heads.P ⟨x,c⟩ o.1 = j.val) :
    heads.pointAction x (c,num₀) o =
      Slot.action ((grid₀).L.position i (tag₀))
        (heads.axisAction x c j i (Fin.cast (congrArg (heads.pointCount x c (num₀)) sector) o.2)) := by
  obtain ⟨j',hj⟩ := j
  change Data.TerminalAlphabet.select heads.P ⟨x,c⟩ o.1 = j' at sector
  subst j'
  let j : Cut.Used (heads.P ⟨x,c⟩) := ⟨_,hj⟩
  by_cases held : (W).hit (phase₀) (⟨(head₀),heads.tag ⟨x,c⟩ j,i⟩ : (W).Point)
  · have mark := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (⟨(head₀),heads.tag ⟨x,c⟩ j,i⟩ : (W).Point) held
    have act : heads.PointMarked ⟨x,c⟩ (num₀) j.val := ⟨hj,i,rfl,mark,held⟩
    let H : (W).MarkedHead := ⟨(head₀),⟨⟨(heads.tag ⟨x,c⟩ j),i⟩,mark⟩⟩
    let size (p : (W).MarkedHead) := ((charts₀) p.1 p.2.val.1 p.2.val.2 p.2.property).n
    let actAt (p : (W).MarkedHead) (r : Fin (size p)) :=
      Slot.action (((W).item p.1).L.position p.2.val.2 p.2.val.1)
        (((charts₀) p.1 p.2.val.1 p.2.val.2 p.2.property).T.U r)
    have same := axis_index_transport size actAt o.2 (b := H)
      (heads.marked_point_head ⟨x,c⟩ j i mark act)
      (heads.pointCount_marked x c (num₀) j.val act) (heads.pointCount_at ⟨x,c⟩ j i mark held)
    rw [heads.axisAction_active x c j i _ held mark]
    refine Eq.trans ?_ same
    unfold pointAction
    exact dite_eq_left act
  · have no : ¬ heads.PointMarked ⟨x,c⟩ (num₀) j.val := by
      rintro ⟨h,k,same,_,reach⟩
      have eq : k = i := (heads.numberedSlots ⟨x,c⟩).injective same
      subst k
      exact held reach
    rw [heads.axisAction_blank x c j i _ held,Slot.action_one,Slot.Grid.position_range]
    unfold pointAction
    exact dite_eq_right no

end Holant.Oracle.Modular.TerminalProjectors
