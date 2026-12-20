import Holant.ResidueTerminalVisitBranchAxes
import Holant.ResidueTerminalSelectedRouteEnd
import Holant.MachineRouteFormalWireRead
import Holant.ResidueTerminalVisitExit

/-! Source endpoint slot frames on a fixed full-shape visit branch. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch
variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)
local notation "Y" => (Input heads joint t)
local notation "q" => (fun y : Y => y.val.val.val)
local notation "root" => (fun y : Y => (q y).origin)
local notation "source" => (fun y : Y => code (q y))
local notation "axis" => (targetAxis heads joint t first)
local notation "shape₀" => (slotShape (D := D) t (axis).1)
local notation "slot₀" => (axis).2
local notation "head" => (fun y : Y => (⟨root y,(S (root y)).formalWire (q y).finish⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] in
theorem target_sector_live (_first : Y) (y : Y) : heads.P (head y) (visitTarget (q y)) ≠ 0 := by
  have same : (S (root y)).visitOwner (Data.formalFlip (q y).finish) =
      (S (root y)).visitOwner (q y).start := y.val.property.1.1.symm
  have label : visitTarget (q y) = (q y).labels (heads.visitTargetPort y.val) := by
    simp [visitTarget,Data.visitExitLabel,visitTargetPort,same]
  have edge := (S (root y)).visitExit_edge (q y).start (q y).finish same
  have live := y.val.val.property (heads.visitTargetPort y.val)
  change heads.P ⟨root y,(S (root y)).formalWire (q y).finish⟩ (visitTarget (q y)) ≠ 0
  rw [label,← edge]
  exact live

omit [(x : X) → Fintype (J x)] in
theorem target_slot_fixed (y : Y) : (S (root y)).formalSlot (q y).finish = slot₀ := by
  have h := congrArg Prod.snd (targetAxis_constant heads joint t y first)
  simpa [targetAxis] using h

omit [(x : X) → Fintype (J x)] in
theorem target_shape_fixed (y : Y) :
    (joint.books (visitTarget (q y))).shape ⟨head y,target_sector_live heads joint t first y⟩ = shape₀ := by
  have same : (S (root y)).visitOwner (Data.formalFlip (q y).finish) =
      (S (root y)).visitOwner (q y).start := y.val.property.1.1.symm
  have label : visitTarget (q y) = (q y).labels (heads.visitTargetPort y.val) := by
    simp [visitTarget,Data.visitExitLabel,visitTargetPort,same]
  have edge := (S (root y)).visitExit_edge (q y).start (q y).finish same
  have h := shape_at_port heads joint t y (heads.visitTargetPort y.val)
  have axisEq := congrArg Prod.fst (targetAxis_constant heads joint t y first)
  have eq : heads.visitPortHead y.val.val (heads.visitTargetPort y.val) = head y :=
    congrArg (fun w => (⟨root y,w⟩ : Data.HeadRequest S)) edge
  rw [show (targetAxis heads joint t first).1 = (targetAxis heads joint t y).1 from axisEq.symm]
  have aux (a b : Fin d) (eh : a = b) (u : heads.P (head y) a ≠ 0)
      (v : heads.P (heads.visitPortHead y.val.val (heads.visitTargetPort y.val)) b ≠ 0) :
      (joint.books a).shape ⟨head y,u⟩ =
        (joint.books b).shape ⟨heads.visitPortHead y.val.val (heads.visitTargetPort y.val),v⟩ := by
    subst b
    exact congrArg (joint.books a).shape (Subtype.ext eq.symm)
  exact (aux _ _ label _ (y.val.val.property (heads.visitTargetPort y.val))).trans h

omit [(x : X) → Fintype (J x)] in
theorem target_slot_positive : 0 < (shape₀ slot₀).val := by
  let state : Oracle.Chart.JointFrame.Book.Active
      (fun w => heads.P w (visitTarget (q first))) := ⟨head first,target_sector_live heads joint t first first⟩
  have guarded : heads.guardedSlot (head first) (visitTarget (q first)) slot₀ ≠ 0 := by
    intro zero
    have nonzero := first.val.property.2.2
    apply nonzero
    simp [Data.routeProjector,Data.formalSlotProjector,routeTable,target_slot_fixed heads joint t first first,zero]
    cases (q first).finish.2 <;> rfl
  have h := ((joint.books (visitTarget (q first))).fit state).shape_positive_of_slot_nonzero slot₀ guarded
  rw [← target_shape_fixed heads joint t first first]
  exact h

def targetSlot (large : ∀ x,d < p x) (y : Y) : SlotLift
    (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
      (root y) (q y).finish (visitTarget (q y))) (Letter (D := D) t axis) :=
  heads.selectedRouteEnd joint root (fun y => (q y).finish) (fun y => visitTarget (q y))
    (target_sector_live heads joint t first) shape₀ (target_shape_fixed heads joint t first)
    slot₀ (target_slot_fixed heads joint t first) (target_slot_positive heads joint t first)
    (fun y => Oracle.Chart.JointFrame.shape_unit (J (root y)) (large (root y)) shape₀ slot₀) y

omit [(x : X) → Fintype (J x)] in
theorem targetSlot_read (large : ∀ x,d < p x) (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) :
    MatRead source (l.pull root) (fun y => (targetSlot heads joint t first large y).U) ∧
      MatRead source (l.pull root) (fun y => (targetSlot heads joint t first large y).V) := by
  have origin : Computes source (fun y => enc (root y)) :=
    Data.TerminalAlphabet.visitRequest_origin.read q (.identity _)
  have finishRead := (Data.TerminalAlphabet.visitRequest_finish («S» := S) (a := d) (b := d) (enc := enc)).read q (show Computes source source from .identity _)
  let data' := data.read root origin
  have headRead : Computes source (fun y => (Data.wireIndex S).inspect enc (head y)) :=
    (Data.wireIndex S).call origin (Book.listed (data.wires.read root origin) (data'.formal_wire finishRead))
  have sector := ((visit_target_read data).read q (show Computes source source from .identity _)).finite.asFin
  have side := finishRead.snd.bool
  exact heads.selected_route_end_read joint root (fun y => (q y).finish) (fun y => visitTarget (q y))
    (target_sector_live heads joint t first) shape₀ (target_shape_fixed heads joint t first)
    slot₀ (target_slot_fixed heads joint t first) (target_slot_positive heads joint t first)
    (fun y => Oracle.Chart.JointFrame.shape_unit (J (root y)) (large (root y)) shape₀ slot₀)
    origin headRead sector side ops

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
