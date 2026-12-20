import Holant.ClassicalRoutePhysicalMenu
import Holant.MachineTerminalVisitRequest
import Holant.ResidueTerminalRouteGuard

/-! Read both end labels and the guarded terminal projections directly
from a canonical route visit query. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Channel.Filtration.Physical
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
local notation "origin" => (fun q : Q => q.origin)

def visitSource (q : Q) : Fin d := (S q.origin).visitLabel q.start q.labels
def visitTarget (q : Q) : Fin d := (S q.origin).visitExitLabel q.start q.finish q.labels

theorem visit_source_read (data : Data.InputData enc S) :
    Tape code (fun _ => Tape.number) visitSource := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  exact (data.read origin Data.TerminalAlphabet.visitRequest_origin).read_visit_label Data.TerminalAlphabet.visitRequest_start
    (Data.TerminalAlphabet.visitRequest_fixed_labels data)

theorem visit_target_read (data : Data.InputData enc S) :
    Tape code (fun _ => Tape.number) visitTarget := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  exact (data.read origin Data.TerminalAlphabet.visitRequest_origin).read_visit_exit_label Data.TerminalAlphabet.visitRequest_start Data.TerminalAlphabet.visitRequest_finish
    (Data.TerminalAlphabet.visitRequest_fixed_labels data)

omit [Nonempty D] in
theorem visit_is_local (data : Data.InputData enc S) :
    Tests code (fun q : Q => (S q.origin).formalVisit q.start q.finish) :=
  (data.read origin Data.TerminalAlphabet.visitRequest_origin).formal_visit Data.TerminalAlphabet.visitRequest_start Data.TerminalAlphabet.visitRequest_finish

omit [Nonempty D] in
theorem visit_node (data : Data.InputData enc S) :
    Read code (fun q : Q => (S q.origin).nodes)
      (fun q => ((S q.origin).formalIncidence q.start).1) :=
  Book.first (((data.read origin Data.TerminalAlphabet.visitRequest_origin).formal_end Data.TerminalAlphabet.visitRequest_start).1)

def visitPortSectorsLive (q : Q) : Prop :=
  ∀ i,heads.P ⟨q.origin,edge (S q.origin).pin (((S q.origin).formalIncidence q.start).1) i⟩
    (q.labels i) ≠ 0

omit [(x : X) → Fintype (J x)] in
theorem visit_port_sectors_live_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) : Tests code heads.visitPortSectorsLive := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  let v (q : Q) := ((S q.origin).formalIncidence q.start).1
  let data' := data.read origin Data.TerminalAlphabet.visitRequest_origin
  have node := visit_node data
  have ports := data'.pos id v (.identity _) node
  have labels := Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data
  apply Book.all ports
  intro Y src r i hr hi
  have root : Computes src (fun y => enc (r y).origin) := Data.TerminalAlphabet.visitRequest_origin.read r hr
  have vertex := node.read r hr
  obtain ⟨wire,side⟩ := data.pin (fun y => (r y).origin) (fun y => v (r y)) i root vertex hi
  let ask (y : Y) : Data.HeadRequest S :=
    ⟨(r y).origin,edge (S (r y).origin).pin (v (r y)) (i y)⟩
  have access : Computes src (fun y => (Data.wireIndex S).inspect enc (ask y)) :=
    (Data.wireIndex S).call root (Book.listed (data.wires.read (fun y => (r y).origin) root) wire)
  have chosen := Book.known (Book.lookup (P := fun _ _ => Fin d)
    (a := fun y => (S (r y).origin).pos (v (r y))) (b := fun _ _ => Book.fixed (Fin d))
    (v := fun y => (r y).labels) (i := i) (ports.read r hr) (labels.read r hr) hi)
  have localOps := ops.read (fun y => (r y).origin) root
  have all := Known.all fun j : Fin d => (chosen.map (· = j)).imp
    (((heads.pRead j).read ask access).eq (MatRead.zero localOps D D)).not
  exact all.iff fun y => ⟨fun h => h ((r y).labels (i y)) rfl,fun h j eq => eq ▸ h⟩

omit [(x : X) → Fintype (J x)] in
theorem visit_source_projector (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) :
    MatRead code (l.pull origin)
      (fun q : Q => Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.origin q.start (visitSource q)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card (D × D)) := ⟨Fintype.card_ne_zero⟩
  let h := data.read origin Data.TerminalAlphabet.visitRequest_origin
  let up : Data.HeadRequest (S ∘ origin) → Data.HeadRequest S := fun w => ⟨w.1.origin,w.2⟩
  have access : Computes ((Data.wireIndex (S ∘ origin)).inspect code)
      (fun w => (Data.wireIndex S).inspect enc (up w)) :=
    (Data.wireIndex S).call (Data.TerminalAlphabet.visitRequest_origin.read Sigma.fst (Data.wireIndex (S ∘ origin)).origin)
      (Data.wireIndex (S ∘ origin)).element
  exact h.read_route_projector (e := l.pull origin) (fun q w => heads.routeTable q.origin w) (Sites.Selection.matrixAlphabet D)
    (fun j i => (heads.routeTable_read ops j i).read up access) Data.TerminalAlphabet.visitRequest_start
    (visit_source_read data).finite

omit [(x : X) → Fintype (J x)] in
theorem visit_target_projector (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) :
    MatRead code (l.pull origin)
      (fun q : Q => Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.origin q.finish (visitTarget q)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card (D × D)) := ⟨Fintype.card_ne_zero⟩
  let h := data.read origin Data.TerminalAlphabet.visitRequest_origin
  let up : Data.HeadRequest (S ∘ origin) → Data.HeadRequest S := fun w => ⟨w.1.origin,w.2⟩
  have access : Computes ((Data.wireIndex (S ∘ origin)).inspect code)
      (fun w => (Data.wireIndex S).inspect enc (up w)) :=
    (Data.wireIndex S).call (Data.TerminalAlphabet.visitRequest_origin.read Sigma.fst (Data.wireIndex (S ∘ origin)).origin)
      (Data.wireIndex (S ∘ origin)).element
  exact h.read_route_projector (e := l.pull origin) (fun q w => heads.routeTable q.origin w) (Sites.Selection.matrixAlphabet D)
    (fun j i => (heads.routeTable_read ops j i).read up access) Data.TerminalAlphabet.visitRequest_finish
    (visit_target_read data).finite

def visitActive (q : Q) : Prop :=
  (S q.origin).formalVisit q.start q.finish ∧
    Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) q.origin q.start (visitSource q) ≠ 0 ∧
    Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) q.origin q.finish (visitTarget q) ≠ 0

omit [(x : X) → Fintype (J x)] in
theorem visit_active_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) : Tests code heads.visitActive := by
  have all := ops.read origin Data.TerminalAlphabet.visitRequest_origin
  exact (visit_is_local data).and
    (((heads.visit_source_projector data ops).eq (MatRead.zero all _ _)).not.and
      ((heads.visit_target_projector data ops).eq (MatRead.zero all _ _)).not)

/-- A locally zero compressed tensor contributes no physical visit. -/
def visitOccupied (live : Q → Prop) (q : Q) : Prop := heads.visitActive q ∧ live q

omit [(x : X) → Fintype (J x)] in
theorem visit_occupied_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {live : Q → Prop}
    (read : Tests code live) : Tests code (heads.visitOccupied live) :=
  (heads.visit_active_read data ops).and read

end Holant.Oracle.Modular.TerminalProjectors
