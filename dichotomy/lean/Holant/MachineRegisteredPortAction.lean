import Holant.MachineRegisteredAxisAction
import Holant.MachineRegisteredAxisLabel
import Holant.ScalarCoverPointPort

/-! A numerical line letter at the wire head specifies an action on every
incident physical port. The tail acts by conjugation, with the same
numbering of axis letters at both ends. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


variable (x : X) (v : Fin (G x).vertices) (i : ports (G x) v)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
variable (j : ((model x).model.scan.Selection.item ⟨v,i⟩).J)
local notation "tag₀" => (heads.tag (place₀) (heads.localBlockEquiv x v i j))

local notation "n₀" => (model x).model
local notation "edge₀" => (Many.ends (G x) ⟨v,i⟩).1
local notation "side₀" => (Many.ends (G x) ⟨v,i⟩).2
local notation "port₀" => heads.localBlockEquiv x v i j
local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
  (t : ((model x).model.scan.Selection.item ⟨v,i⟩).L.I)
local notation "axis₀" => (rename₀).axis t
local notation "num₀" => slotNumber (model:=model) (place₀) (axis₀)
local notation "label₀" => (heads.axisLabel x pop u (edge₀,num₀) (port₀).val)
local notation "global₀" => (⟨headAt (Many.ends (G x)) (edge₀),(tag₀),axis₀⟩ : (W).Point)
local notation "local₀" => (⟨⟨v,i⟩,j,t⟩ : (W).Point)

theorem port_face : PortFace (global₀) (local₀) (side₀) :=
  portFace_head (n₀).restart.aligned _ _ rfl
    ((heads.portTag_eq x v i j).heq.trans ((rename₀).on_block j)) ((rename₀).on_axis t)

def portAction : Channel.Op ((source₀).L.T j t) :=
  faceMove (side₀) (heads.portCell x v i j t)
    (heads.axisAction x (edge₀) (port₀) (axis₀) label₀)

private theorem port_identity {U V : Type} [DecidableEq U] [DecidableEq V]
    (b : Bool) (e : U ≃ V) : faceMove b e 1 = 1 := by
  ext s t
  cases b <;> simp [faceMove,Many.Local.faceAction,Matrix.one_apply,e.injective.eq_iff]

private theorem slot_identity (z₀ : (W).Point) :
    slotAction z₀ 1 = ((W).item z₀.1).E z₀.2.1 :=
  (Slot.action_one _).trans (((W).item z₀.1).L.position_range z₀.2.2 z₀.2.1)

theorem portAction_blank (off : ¬ (W).hit (phase₀) (local₀)) :
    heads.portAction x v i j pop u t = 1 := by
  have inactive := mt ((heads.port_face x v i j t).hit (phase₀)).mp off
  unfold portAction
  rw [heads.axisAction_blank x (edge₀) (port₀) (axis₀) label₀ inactive]
  exact @port_identity _ _ ((source₀).L.eq j t) ((target₀).L.eq (tag₀) (axis₀)) (side₀)
    (heads.portCell x v i j t)

theorem portAction_held (on : (W).hit (phase₀) (local₀)) (mark : (W).witnessed (local₀)) :
    packetAdmits (charts₀) (local₀) mark (heads.portAction x v i j pop u t) ∧
    slotAction (local₀) (heads.portAction x v i j pop u t) =
      Many.Local.faceAction (side₀) (slotAction (global₀)
        (heads.axisAction x (edge₀) (port₀) (axis₀) label₀)) := by
  have face := heads.port_face x v i j t
  have held := (face.hit (phase₀)).mpr on
  have hx := hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (global₀) held
  have move := face.slotAction (fun _ => rfl) (n₀).placement.coherent hx mark
    (heads.portCell x v i j t) (heads.portCell_heq x v i j t)
    (heads.axisAction x (edge₀) (port₀) (axis₀) label₀)
  exact ⟨move.2.mp (heads.axisAction_admits x (edge₀) (port₀) (axis₀) label₀ held hx),move.1⟩

theorem portAction_facing :
    slotAction (local₀) (heads.portAction x v i j pop u t) =
      Many.Local.faceAction (side₀) (slotAction (global₀)
        (heads.axisAction x (edge₀) (port₀) (axis₀) label₀)) := by
  by_cases on : (W).hit (phase₀) (local₀)
  · exact (heads.portAction_held x v i j pop u t on
      (hit_witnessed (n₀).restart.valid ((n₀).scan.flat (n₀).phase) (local₀) on)).2
  · have inactive := mt ((heads.port_face x v i j t).hit (phase₀)).mp on
    rw [heads.portAction_blank x v i j pop u t on,
      heads.axisAction_blank x (edge₀) (port₀) (axis₀) label₀ inactive]
    have sector := head_sector_face (n₀).restart.aligned (fun _ => rfl) ⟨v,i⟩ j (tag₀)
      ((heads.portTag_eq x v i j).heq.trans ((rename₀).on_block j))
    exact (slot_identity (model := model) x (local₀)).trans
      (sector.symm.trans (congrArg (Many.Local.faceAction (side₀))
        (slot_identity (model := model) x (global₀)).symm))

end Holant.Oracle.Modular.TerminalProjectors
