import Holant.ClassicalRoutePhysicalMenu
import Holant.MachineTerminalPointIndex
import Holant.ResidueTerminalRouteGuard

/-! Read whether a padded formal incidence/slot and sector is a real
terminal point, using that point's actual guarded projector. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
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
local notation "box" => Fintype.card (D × D)

def pointProjector (x : X) (p : Data.TerminalPoint S d d x) : Matrix (Fin box) (Fin box) (J x) :=
  Data.routeProjector heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x p.1 p.2

def pointPresent (x : X) (p : Data.TerminalPoint S d d x) : Prop :=
  heads.P ⟨x,(S x).formalWire p.1⟩ p.2 ≠ 0 ∧ heads.pointProjector x p ≠ 0

omit [(x : X) → Fintype (J x)] in
theorem point_projector_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (r : Y → X)
    (p : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (endRead : Tape source (fun _ => endCode) (fun y => (p y).1))
    (sectorRead : Tape source (fun _ => Tape.number) (fun y => (p y).2)) :
    MatRead source (l.pull r) (fun y => heads.pointProjector (r y) (p y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero box := ⟨Fintype.card_ne_zero⟩
  let up : Data.HeadRequest (S ∘ r) → Data.HeadRequest S := fun w => ⟨r w.1,w.2⟩
  have access : Computes ((Data.wireIndex (S ∘ r)).inspect source)
      (fun w => (Data.wireIndex S).inspect enc (up w)) :=
    (Data.wireIndex S).call (hr.read Sigma.fst (Data.wireIndex (S ∘ r)).origin)
      (Data.wireIndex (S ∘ r)).element
  exact (data.read r hr).read_route_projector (fun y w => heads.routeTable (r y) w)
    (Pauli.Sites.Selection.matrixAlphabet D) (fun j i => (heads.routeTable_read ops j i).read up access)
    endRead sectorRead.finite

omit [(x : X) → Fintype (J x)] in
theorem point_present_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (r : Y → X)
    (p : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (endRead : Tape source (fun _ => endCode) (fun y => (p y).1))
    (sectorRead : Tape source (fun _ => Tape.number) (fun y => (p y).2)) :
    Tests source (fun y => heads.pointPresent (r y) (p y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  have wire : Read source (fun y => (S (r y)).wires) (fun y => (S (r y)).formalWire (p y).1) :=
    Book.at_slot (data.wires.read r hr) (fun y => (finProdFinEquiv.symm (p y).1.1).1)
      (endRead.fst.finite.div (.const _ d))
  let ask (y : Y) : Data.HeadRequest S := ⟨r y,(S (r y)).formalWire (p y).1⟩
  have access : Computes source (fun y => (Data.wireIndex S).inspect enc (ask y)) :=
    (Data.wireIndex S).call hr (Book.listed (data.wires.read r hr) wire)
  have choice : Tests source (fun y => (p y).2) :=
    Known.finite fun j => (sectorRead.finite.eq (.const _ j.val)).iff (fun _ => Fin.ext_iff.symm)
  have active := Known.all fun j : Fin d => (choice.map (· = j)).imp
    (((heads.pRead j).read ask access).eq (MatRead.zero (ops.read r hr) D D)).not
  have active' := active.iff fun y => ⟨fun h => h (p y).2 rfl,fun h j eq => eq ▸ h⟩
  have projector := heads.point_projector_read data ops r p hr endRead sectorRead
  exact active'.and ((projector.eq (MatRead.zero (ops.read r hr) _ _)).not)

def pointAcross (x : X) (p q : Data.TerminalPoint S d d x) : Prop :=
  heads.pointPresent x p ∧ heads.pointPresent x q ∧
    q.1 = formalFlip p.1 ∧ q.2 = p.2

omit [(x : X) → Fintype (J x)] in
theorem point_across_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (r : Y → X)
    (p q : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (pe : Tape source (fun _ => endCode) (fun y => (p y).1))
    (ps : Tape source (fun _ => Tape.number) (fun y => (p y).2))
    (qe : Tape source (fun _ => endCode) (fun y => (q y).1))
    (qs : Tape source (fun _ => Tape.number) (fun y => (q y).2)) :
    Tests source (fun y => heads.pointAcross (r y) (p y) (q y)) := by
  have flip : Tape source (fun _ => endCode) (fun y => formalFlip (p y).1) :=
    pe.fst.of_pair (Tape.of_bool (pe.snd.bool.map Bool.not))
  exact (heads.point_present_read data ops r p hr pe ps).and
    ((heads.point_present_read data ops r q hr qe qs).and
      ((qe.eq flip (fun _ => end_unique)).and (qs.eq ps (fun _ => Tape.number_unique))))

end Holant.Oracle.Modular.TerminalProjectors
