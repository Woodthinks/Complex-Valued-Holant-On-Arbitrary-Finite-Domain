import Holant.ResidueTerminalPointQuery
import Holant.ResidueTerminalVisitQuery

/-! A same-vertex propagation edge is witnessed by a live compressed
local tensor and the bond between its two actual port slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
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
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable (live bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)

def pointLocalBond (x : X) (p q : Data.TerminalPoint S d d x) : Prop :=
  heads.pointPresent x p ∧ heads.pointPresent x q ∧
  ∃ labels : (S x).I (((S x).formalIncidence p.1).1) → Fin d,
    let request : Q := ⟨x,p.1,formalFlip q.1,labels⟩
    (S x).formalVisit request.start request.finish ∧
      visitSource request = p.2 ∧ visitTarget request = q.2 ∧ live request ∧ bond request

omit [(x : X) → Fintype (J x)] in
theorem point_local_bond_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond) (r : Y → X)
    (p q : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (pe : Tape source (fun _ => endCode) (fun y => (p y).1))
    (ps : Tape source (fun _ => Tape.number) (fun y => (p y).2))
    (qe : Tape source (fun _ => endCode) (fun y => (q y).1))
    (qs : Tape source (fun _ => Tape.number) (fun y => (q y).2)) :
    Tests source (fun y => heads.pointLocalBond live bond (r y) (p y) (q y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let v (y : Y) := ((S (r y)).formalIncidence (p y).1).1
  have node := Book.first (((data.read r hr).formal_end pe).1)
  have ports := (data.read r hr).pos id v (.identity _) node
  have labels : Listable source (fun y => Data.TerminalAlphabet.visitBook (r y) (p y).1) := by
    apply Book.list_functions ports
      (fun y => (Book.length (fun y => (S (r y)).pos (v y)) y).le.trans (arity (r y) (v y)))
    intro Z src u i hu hi
    exact Book.list_fin (.const _ d)
  have flip : Tape source (fun _ => endCode) (fun y => formalFlip (q y).1) :=
    qe.fst.of_pair (Tape.of_bool (qe.snd.bool.map Bool.not))
  have localTest : Tests source (fun y => ∃ labels : (S (r y)).I (v y) → Fin d,
      let request : Q := ⟨r y,(p y).1,formalFlip (q y).1,labels⟩
      (S (r y)).formalVisit request.start request.finish ∧
        visitSource request = (p y).2 ∧ visitTarget request = (q y).2 ∧ live request ∧ bond request) := by
    apply Book.any labels
    intro Z src u a hu ha
    let ask (z : Z) : Q := ⟨r (u z),(p (u z)).1,formalFlip (q (u z)).1,a z⟩
    have call : Computes src (fun z => code (ask z)) :=
      Data.TerminalAlphabet.visitRequest_call (r ∘ u) (fun z => (p (u z)).1) (fun z => formalFlip (q (u z)).1) a
        (hr.read u hu) (pe.read u hu) (flip.read u hu) ha
    have sameP := (visit_source_read data).read ask call |>.eq (ps.read u hu) (fun _ => Tape.number_unique)
    have sameQ := (visit_target_read data).read ask call |>.eq (qs.read u hu) (fun _ => Tape.number_unique)
    exact ((visit_is_local data).read ask call).and
      (sameP.and (sameQ.and ((liveRead.read ask call).and (bondRead.read ask call))))
  exact (heads.point_present_read data ops r p hr pe ps).and
    ((heads.point_present_read data ops r q hr qe qs).and localTest)

/-- A source is an occupied local tensor whose selected point has no
bond to any other slot at that vertex. -/
def pointFreeSeed (x : X) (p : Data.TerminalPoint S d d x) : Prop :=
  heads.pointPresent x p ∧
  ∃ labels : (S x).I (((S x).formalIncidence p.1).1) → Fin d,
    let base : Q := ⟨x,p.1,p.1,labels⟩
    visitSource base = p.2 ∧ live base ∧
      ∀ t : End ((S x).formalSize d),
        let request : Q := ⟨x,p.1,formalFlip t,labels⟩
        (S x).formalVisit request.start request.finish →
          ¬(heads.visitPortSectorsLive request ∧ heads.visitActive request ∧ bond request)

omit [(x : X) → Fintype (J x)] in
theorem point_free_seed_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond) (r : Y → X)
    (p : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (pe : Tape source (fun _ => endCode) (fun y => (p y).1))
    (ps : Tape source (fun _ => Tape.number) (fun y => (p y).2)) :
    Tests source (fun y => heads.pointFreeSeed live bond (r y) (p y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let v (y : Y) := ((S (r y)).formalIncidence (p y).1).1
  have node := Book.first (((data.read r hr).formal_end pe).1)
  have ports := (data.read r hr).pos id v (.identity _) node
  have labels : Listable source (fun y => Data.TerminalAlphabet.visitBook (r y) (p y).1) := by
    apply Book.list_functions ports
      (fun y => (Book.length (fun y => (S (r y)).pos (v y)) y).le.trans (arity (r y) (v y)))
    intro Z src u i hu hi
    exact Book.list_fin (.const _ d)
  have tested : Tests source (fun y => ∃ labels : (S (r y)).I (v y) → Fin d,
      let base : Q := ⟨r y,(p y).1,(p y).1,labels⟩
      visitSource base = (p y).2 ∧ live base ∧
        ∀ t : End ((S (r y)).formalSize d),
          let request : Q := ⟨r y,(p y).1,formalFlip t,labels⟩
          (S (r y)).formalVisit request.start request.finish →
            ¬(heads.visitPortSectorsLive request ∧ heads.visitActive request ∧ bond request)) := by
    apply Book.any labels
    intro Z src u a hu ha
    let base (z : Z) : Q := ⟨r (u z),(p (u z)).1,(p (u z)).1,a z⟩
    have call : Computes src (fun z => code (base z)) :=
      Data.TerminalAlphabet.visitRequest_call (r ∘ u) (fun z => (p (u z)).1) (fun z => (p (u z)).1) a
        (hr.read u hu) (pe.read u hu) (pe.read u hu) ha
    have sourceEq := (visit_source_read data).read base call |>.eq (ps.read u hu) (fun _ => Tape.number_unique)
    have ends := list_ends ((data.read (r ∘ u) (hr.read u hu)).formal_size d)
    have free : Tests src (fun z => ∀ t : End ((S (r (u z))).formalSize d),
        let request : Q := ⟨r (u z),(p (u z)).1,formalFlip t,a z⟩
        (S (r (u z))).formalVisit request.start request.finish →
          ¬(heads.visitPortSectorsLive request ∧ heads.visitActive request ∧ bond request)) := by
      apply Book.all ends
      intro W tape w t hw ht
      have flip : Tape tape (fun _ => endCode) (fun z => formalFlip (t z)) :=
        ht.fst.of_pair (Tape.of_bool (ht.snd.bool.map Bool.not))
      let request (z : W) : Q := ⟨r (u (w z)),(p (u (w z))).1,formalFlip (t z),a (w z)⟩
      have call' : Computes tape (fun z => code (request z)) :=
        Data.TerminalAlphabet.visitRequest_call (r ∘ u ∘ w) (fun z => (p (u (w z))).1) (fun z => formalFlip (t z))
          (fun z => a (w z)) ((hr.read u hu).read w hw) ((pe.read u hu).read w hw) flip (ha.read w hw)
      exact ((visit_is_local data).read request call').imp
        (((heads.visit_port_sectors_live_read data ops).read request call').and
          (((heads.visit_active_read data ops).read request call').and (bondRead.read request call'))).not
    exact sourceEq.and ((liveRead.read base call).and free)
  exact (heads.point_present_read data ops r p hr pe ps).and tested

def pointStep (x : X) (p q : Data.TerminalPoint S d d x) : Prop :=
  heads.pointAcross x p q ∨ heads.pointLocalBond live bond x p q

omit [(x : X) → Fintype (J x)] in
theorem point_seed_present {x : X} {p : Data.TerminalPoint S d d x}
    (h : heads.pointFreeSeed live bond x p) : heads.pointPresent x p := h.1

omit [(x : X) → Fintype (J x)] in
theorem point_step_present_left {x : X} {p q : Data.TerminalPoint S d d x}
    (h : heads.pointStep live bond x p q) : heads.pointPresent x p := by
  rcases h with h|h
  · exact h.1
  · exact h.1

omit [(x : X) → Fintype (J x)] in
theorem point_step_present_right {x : X} {p q : Data.TerminalPoint S d d x}
    (h : heads.pointStep live bond x p q) : heads.pointPresent x q := by
  rcases h with h|h
  · exact h.2.1
  · exact h.2.1

omit [(x : X) → Fintype (J x)] in
theorem point_step_read {Y : Type} {source : Y → Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond) (r : Y → X)
    (p q : ∀ y,Data.TerminalPoint S d d (r y))
    (hr : Computes source (fun y => enc (r y)))
    (pe : Tape source (fun _ => endCode) (fun y => (p y).1))
    (ps : Tape source (fun _ => Tape.number) (fun y => (p y).2))
    (qe : Tape source (fun _ => endCode) (fun y => (q y).1))
    (qs : Tape source (fun _ => Tape.number) (fun y => (q y).2)) :
    Tests source (fun y => heads.pointStep live bond (r y) (p y) (q y)) :=
  (heads.point_across_read data ops r p q hr pe ps qe qs).or
    (heads.point_local_bond_read live bond data ops arity liveRead bondRead r p q hr pe ps qe qs)

omit [(x : X) → Fintype (J x)] in
theorem point_propagation_program (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond) :
    Oracle.Propagation.Program enc (Data.terminalPointIndex («S» := S) (a := d) (b := d))
      (heads.pointFreeSeed live bond) (heads.pointStep live bond) :=
  data.terminal_point_program (heads.pointFreeSeed live bond) (heads.pointStep live bond)
    (heads.point_free_seed_read live bond data ops arity liveRead bondRead)
    (heads.point_step_read live bond data ops arity liveRead bondRead)

omit [(x : X) → Fintype (J x)] in
theorem point_reachable_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond)
    (p : ∀ x,Data.TerminalPoint S d d x)
    (pointRead : (Data.terminalPointIndex («S» := S) (a := d) (b := d)).Item false (fun _ => True) enc p) :
    Tests enc (fun x => Oracle.Propagation.closure (heads.pointFreeSeed live bond x)
      (heads.pointStep live bond x) (p x)) :=
  (heads.point_propagation_program live bond data ops arity liveRead bondRead).solve pointRead

end Holant.Oracle.Modular.TerminalProjectors
