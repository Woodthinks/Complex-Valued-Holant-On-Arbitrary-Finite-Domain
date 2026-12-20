import Holant.ResidueTerminalVisitQuery
import Holant.ResidueTerminalRouteProduction
import Holant.MachineRouteVisitCases
import Holant.ClassicalRouteVisitComparison

/-! Assemble the actual guarded endpoints, compressed-table occupancy and
the pure-column reader into the visit program used by the route panel. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Routing Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)

variable (live pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)

def VisitPure := {q : Q // heads.visitOccupied live q ∧ pure q}

variable (selected : ∀ q : heads.VisitPure live pure,Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

def visitCompiled (q : Q) : Option (Key d box (J q.origin)) := by
  let _ : NeZero box := ⟨Fintype.card_ne_zero⟩
  exact compiledVisit (active := heads.visitOccupied live) (pure := pure)
    (source := visitSource) (target := visitTarget)
    (P := fun q => Data.routeProjector heads.routeTable e₀ q.origin q.start (visitSource q))
    («Q» := fun q => Data.routeProjector heads.routeTable e₀ q.origin q.finish (visitTarget q)) selected q

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem visit_compiled_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (liveRead : Tests code live) (pureRead : Tests code pure)
    (selectedRead : Keys (fun q : heads.VisitPure live pure => code q.val)
      (l.pull (fun q => q.val.origin)) selected) :
    Tape code (fun q => Tape.opt (keyCode (l.scalar q.origin))) (heads.visitCompiled live pure selected) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero box := ⟨Fintype.card_ne_zero⟩
  exact compiledVisit_read (ops.read (fun q : Q => q.origin) Data.TerminalAlphabet.visitRequest_origin)
    (heads.visit_occupied_read data ops liveRead) pureRead (visit_source_read data)
    (visit_target_read data) (heads.visit_source_projector data ops)
    (heads.visit_target_projector data ops) selected selectedRead

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem visit_compiled_pure (q : Q) (h : heads.visitOccupied live q ∧ pure q) :
    heads.visitCompiled live pure selected q = some (selected ⟨q,h⟩) := by
  simp [visitCompiled,compiledVisit,h]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem visit_compiled_reset (q : Q) (h : heads.visitOccupied live q) (hp : ¬pure q) :
    heads.visitCompiled live pure selected q = some (visitSource q,visitTarget q,
      ClassicalSum.Cycle.Transition.Z
        (Data.routeProjector heads.routeTable e₀ q.origin q.start (visitSource q))
        (Data.routeProjector heads.routeTable e₀ q.origin q.finish (visitTarget q))) := by
  simp [visitCompiled,compiledVisit,h,hp]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem visit_compiled_absent (q : Q) (h : ¬heads.visitOccupied live q) :
    heads.visitCompiled live pure selected q = none := by
  simp [visitCompiled,compiledVisit,h]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- The native dimension may vary with the selected pair of joint
shapes. Each fixed shape branch supplies its own readable pure key. -/
theorem visit_compiled_from_shapes (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (liveRead : Tests code live) (pureRead : Tests code pure)
    {T : Type} (shape : heads.VisitPure live pure → T)
    (known : Tests (fun q : heads.VisitPure live pure => code q.val) shape)
    (key : ∀ t,∀ q : {q : heads.VisitPure live pure // shape q = t},Key d box (J q.val.val.origin))
    (read : ∀ t,Keys (fun q : {q : heads.VisitPure live pure // shape q = t} => code q.val.val)
      (l.pull (fun q => q.val.val.origin)) (key t)) :
    ∃ selected : ∀ q : heads.VisitPure live pure,Key d box (J q.val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar q.origin))) (heads.visitCompiled live pure selected) ∧
      ∀ t q,selected q.val = key t q := by
  let _ : NeZero box := ⟨Fintype.card_ne_zero⟩
  obtain ⟨selected,selectedRead,branches⟩ := keys_from_known_shape
    (K := fun q : heads.VisitPure live pure => J q.val.origin)
    (e := l.pull (fun q : heads.VisitPure live pure => q.val.origin)) known key read
  exact ⟨selected,heads.visit_compiled_read live pure selected data ops liveRead pureRead selectedRead,branches⟩

omit [(x : X) → Fintype (J x)] in
theorem routeSite_presented_compiled {w m : ℕ} (bound : d ≤ w)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (pureRead : Tests code pure)
    (selectedRead : Keys (fun q : heads.VisitPure live pure => code q.val)
      (l.pull (fun q => q.val.origin)) selected)
    {V : X → Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {guide : ∀ x,Guide ((S x).formalSize d) d} (guided : Guided enc guide)
    (limited : ∀ x,(heads.routeSite bound (fun x s t a => heads.visitCompiled live pure selected ⟨x,s,t,a⟩) x).Limited (guide x) w) :
    Presented enc (fun x => (heads.routeSite bound (fun x s t a => heads.visitCompiled live pure selected ⟨x,s,t,a⟩) x).panelRegrouped
      (V x) (guide x) (numberedRegroup e₀) (limited x)) m :=
  heads.routeSite_presented_from_request bound data ops arity (heads.visitCompiled live pure selected)
    (heads.visit_compiled_read live pure selected data ops liveRead pureRead selectedRead) lines guided limited

end Holant.Oracle.Modular.TerminalProjectors

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Many.Restart Pauli ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)

variable (live pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure live pure,Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (q : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D))) (a c : Pauli.Route.SpinFrame D (Ω q.origin))

local notation "ν" => (model q.origin).model.place
local notation "j" => (θ q.origin).toRingHom
local notation "A₀" => Pauli.Route.numberedGauge e₀ a.1
local notation "C₀" => Pauli.Route.numberedGauge e₀ c.1
local notation "U" => Pauli.Route.numberedGauge e₀ a.2
local notation "V" => Pauli.Route.numberedGauge e₀ c.2
local notation "P'" => Data.routeProjector heads.routeTable e₀ q.origin q.start (visitSource q)
local notation "Q'" => Data.routeProjector heads.routeTable e₀ q.origin q.finish (visitTarget q)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem visit_compiled_rel
    (P Q₀ M₀ N₀ : Matrix (Fin box) (Fin box) ℂ)
    (forward backward : ∀ y : heads.VisitPure live pure,Matrix (Fin box) (Fin box) (J y.val.origin))
    (key : ∀ y,selected y = (visitSource y.val,visitTarget y.val,C (forward y) (backward y)))
    (start : heads.visitOccupied live q → ¬pure q → Along ν ((A₀).U * P * (A₀).V) ((U).U * (P').map j * (U).V))
    (finish : heads.visitOccupied live q → ¬pure q → Along ν ((C₀).U * Q₀ * (C₀).V) ((V).U * (Q').map j * (V).V))
    (trace : heads.visitOccupied live q → ¬pure q → ((V).U * (Q').map j * (V).V).trace ≠ 0)
    (fwd : ∀ h : heads.visitOccupied live q ∧ pure q,
      Along ν ((A₀).U * M₀ * (C₀).V) ((U).U * (forward ⟨q,h⟩).map j * (V).V))
    (bwd : ∀ h : heads.visitOccupied live q ∧ pure q,
      Along ν ((C₀).U * N₀ * (A₀).V) ((V).U * (backward ⟨q,h⟩).map j * (U).V)) :
    Option.Rel (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
      Subtype.val_injective).reads a c))
      (routeVisitKey (decide (heads.visitOccupied live q)) (decide (pure q))
        (visitSource q) (visitTarget q) P Q₀ M₀ N₀)
      (heads.visitCompiled live pure selected q) := by
  by_cases ha : heads.visitOccupied live q
  · by_cases hp : pure q
    · rw [heads.visit_compiled_pure live pure selected q ⟨ha,hp⟩,key ⟨q,ha,hp⟩]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_true hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,Pauli.Route.Comparison.pure_visit e₀ a c (fwd ⟨ha,hp⟩) (bwd ⟨ha,hp⟩)⟩
    · rw [heads.visit_compiled_reset live pure selected q ha hp]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_false hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,Pauli.Route.Comparison.reset_visit e₀ a c
        (start ha hp) (finish ha hp) (trace ha hp)⟩
  · rw [heads.visit_compiled_absent live pure selected q ha]
    simp [routeVisitKey,ha]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- Assemble a visit after the physical and numerical branch transfers
have already been compared in their actual endpoint frames. -/
theorem visit_compiled_rel_of_reads
    (P Q₀ M₀ N₀ : Matrix (Fin box) (Fin box) ℂ)
    (forward backward : ∀ y : heads.VisitPure live pure,Matrix (Fin box) (Fin box) (J y.val.origin))
    (key : ∀ y,selected y = (visitSource y.val,visitTarget y.val,C (forward y) (backward y)))
    (reset : heads.visitOccupied live q → ¬pure q →
      (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
        Subtype.val_injective).reads a c (Z P Q₀) (Z P' Q'))
    (paired : ∀ h : heads.visitOccupied live q ∧ pure q,
      (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
        Subtype.val_injective).reads a c (C M₀ N₀)
          (C (forward ⟨q,h⟩) (backward ⟨q,h⟩))) :
    Option.Rel (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
      Subtype.val_injective).reads a c))
      (routeVisitKey (decide (heads.visitOccupied live q)) (decide (pure q))
        (visitSource q) (visitTarget q) P Q₀ M₀ N₀)
      (heads.visitCompiled live pure selected q) := by
  by_cases ha : heads.visitOccupied live q
  · by_cases hp : pure q
    · rw [heads.visit_compiled_pure live pure selected q ⟨ha,hp⟩,key ⟨q,ha,hp⟩]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_true hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,paired ⟨ha,hp⟩⟩
    · rw [heads.visit_compiled_reset live pure selected q ha hp]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_false hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,reset ha hp⟩
  · rw [heads.visit_compiled_absent live pure selected q ha]
    simp [routeVisitKey,ha]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- A single physical row needs only the comparison for its own
selected key, with no global choice of its two boxed matrices. -/
theorem visit_compiled_rel_of_local_reads
    (P Q₀ M₀ N₀ : Matrix (Fin box) (Fin box) ℂ)
    (reset : heads.visitOccupied live q → ¬pure q →
      (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
        Subtype.val_injective).reads a c (Z P Q₀) (Z P' Q'))
    (paired : ∀ h : heads.visitOccupied live q ∧ pure q,
      ∃ M N : Matrix (Fin box) (Fin box) (J q.origin),
        selected ⟨q,h⟩ = (visitSource q,visitTarget q,C M N) ∧
        (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
          Subtype.val_injective).reads a c (C M₀ N₀) (C M N)) :
    Option.Rel (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
      Subtype.val_injective).reads a c))
      (routeVisitKey (decide (heads.visitOccupied live q)) (decide (pure q))
        (visitSource q) (visitTarget q) P Q₀ M₀ N₀)
      (heads.visitCompiled live pure selected q) := by
  by_cases ha : heads.visitOccupied live q
  · by_cases hp : pure q
    · obtain ⟨M,N,formula,comparison⟩ := paired ⟨ha,hp⟩
      rw [heads.visit_compiled_pure live pure selected q ⟨ha,hp⟩,formula]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_true hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,comparison⟩
    · rw [heads.visit_compiled_reset live pure selected q ha hp]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_false hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,reset ha hp⟩
  · rw [heads.visit_compiled_absent live pure selected q ha]
    simp [routeVisitKey,ha]

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
/-- A traced pure key may be compared directly, retaining the exact
boxed transition selected by the machine. -/
theorem visit_compiled_rel_of_key_reads
    (P Q₀ M₀ N₀ : Matrix (Fin box) (Fin box) ℂ)
    (reset : heads.visitOccupied live q → ¬pure q →
      (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
        Subtype.val_injective).reads a c (Z P Q₀) (Z P' Q'))
    (paired : ∀ h : heads.visitOccupied live q ∧ pure q,
      (selected ⟨q,h⟩).1 = visitSource q ∧ (selected ⟨q,h⟩).2.1 = visitTarget q ∧
      (Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
        Subtype.val_injective).reads a c (C M₀ N₀) (selected ⟨q,h⟩).2.2) :
    Option.Rel (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀ (ν).A.subtype (ν).reduce j
      Subtype.val_injective).reads a c))
      (routeVisitKey (decide (heads.visitOccupied live q)) (decide (pure q))
        (visitSource q) (visitTarget q) P Q₀ M₀ N₀)
      (heads.visitCompiled live pure selected q) := by
  by_cases ha : heads.visitOccupied live q
  · by_cases hp : pure q
    · rw [heads.visit_compiled_pure live pure selected q ⟨ha,hp⟩]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_true hp,ite_true]
      obtain ⟨hs,ht,h⟩ := paired ⟨ha,hp⟩
      exact Option.Rel.some ⟨hs.symm,ht.symm,h⟩
    · rw [heads.visit_compiled_reset live pure selected q ha hp]
      simp only [routeVisitKey,decide_eq_true ha,decide_eq_false hp,ite_true]
      exact Option.Rel.some ⟨rfl,rfl,reset ha hp⟩
  · rw [heads.visit_compiled_absent live pure selected q ha]
    simp [routeVisitKey,ha]

end Holant.Oracle.Modular.TerminalProjectors
