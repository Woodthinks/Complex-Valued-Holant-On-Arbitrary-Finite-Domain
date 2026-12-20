import Holant.ResidueTerminalRouteGuard
import Holant.ResidueTerminalRouteTables
import Holant.ClassicalRouteRegroupedCatalog
import Holant.ResidueTerminalRouteNames
import Holant.MachineTerminalVisitRequest

/-! The route panel is compiled from the terminal scan, the actual
wire inventory and the same guarded slot matrices at every query. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Routing Many.Restart Pauli ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "ends" => (fun x => End ((S x).formalSize d))
local notation "vertex" => (fun x (s : ends x) => ((S x).formalIncidence s).1)

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

variable {w m : ℕ} (bound : (Fintype.card D) ≤ w)
  (visit : ∀ x (s _t : (fun x => End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))) x), (((terminalData T G ρ e i₀ z) x).I ((fun x (s : (fun x => End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))) x) => (((terminalData T G ρ e i₀ z) x).formalIncidence s).1) x s) → Fin (Fintype.card D)) →
    Option (Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J x)))

def routeSite (x : X) :=
  Data.TerminalAlphabet.independentRouteTable heads.P bound heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D) visit x

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem routeSite_depends (x : X) : Site.Reads (heads.routeSite bound visit x) :=
  Data.TerminalAlphabet.independentRouteTable_depend heads.P bound heads.routeTable
    (Pauli.Sites.Selection.matrixAlphabet D) visit x

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem routeSite_prepared (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (readVisit : ∀ {Y : Type} {code : Y → Word} (u : Y → X) (s t : ∀ y,ends (u y))
      (a : ∀ y,(S (u y)).I (vertex (u y) (s y)) → Fin d), Computes code (fun y => enc (u y)) →
      Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
      Book.Read code (fun y => Data.TerminalAlphabet.visitBook (u y) (s y)) a →
      Tape code (fun y => Tape.opt (keyCode (l.scalar (u y))))
        (fun y => visit (u y) (s y) (t y) (a y)))
    {V : X → Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {guide : ∀ x,Guide ((S x).formalSize d) d} (guided : Guided enc guide) :
    Prepared enc l (Data.TerminalAlphabet.sort heads.P bound) V guide (heads.routeSite bound visit) m := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card (D × D)) := ⟨Fintype.card_ne_zero⟩
  have read := Data.TerminalAlphabet.independentRouteTable_read heads.P bound heads.routeTable
    (Pauli.Sites.Selection.matrixAlphabet D) visit data ops heads.pRead
    (heads.routeTable_read ops) arity readVisit
  exact Data.TerminalAlphabet.independentRouteTable_prepared heads.P bound heads.routeTable
    (Pauli.Sites.Selection.matrixAlphabet D) visit data ops heads.pRead arity read lines guided

omit [(x : X) → Fintype (J x)] in
theorem routeSite_presented (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (readVisit : ∀ {Y : Type} {code : Y → Word} (u : Y → X) (s t : ∀ y,ends (u y))
      (a : ∀ y,(S (u y)).I (vertex (u y) (s y)) → Fin d), Computes code (fun y => enc (u y)) →
      Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
      Book.Read code (fun y => Data.TerminalAlphabet.visitBook (u y) (s y)) a →
      Tape code (fun y => Tape.opt (keyCode (l.scalar (u y))))
        (fun y => visit (u y) (s y) (t y) (a y)))
    {V : X → Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {guide : ∀ x,Guide ((S x).formalSize d) d} (guided : Guided enc guide)
    (limited : ∀ x,(heads.routeSite bound visit x).Limited (guide x) w) :
    Presented enc (fun x => (heads.routeSite bound visit x).panelRegrouped (V x) (guide x)
      (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)) (limited x)) m :=
  (heads.routeSite_prepared bound visit data ops arity readVisit lines guided).presented_regrouped
    ops (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)) limited

omit [(x : X) → Fintype (J x)] in
/-- A single program on the original visit request supplies every
family of route visits, including independently chosen loop ends. -/
theorem routeSite_presented_from_request (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (query : ∀ q : Data.TerminalAlphabet.VisitRequest S d d,Option (Oracle.Transfer.Key d (Fintype.card (D × D)) (J q.origin)))
    (queryRead : Tape (Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc)
      (fun q => Tape.opt (keyCode (l.scalar q.origin))) query)
    {V : X → Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {guide : ∀ x,Guide ((S x).formalSize d) d} (guided : Guided enc guide)
    (limited : ∀ x,(heads.routeSite bound (fun x s t a => query ⟨x,s,t,a⟩) x).Limited (guide x) w) :
    Presented enc (fun x => (heads.routeSite bound (fun x s t a => query ⟨x,s,t,a⟩) x).panelRegrouped
      (V x) (guide x) (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)) (limited x)) m := by
  refine heads.routeSite_presented bound (fun x s t a => query ⟨x,s,t,a⟩) data ops arity ?_ lines guided limited
  intro Y code r s t labels hr hs ht hl
  exact Data.TerminalAlphabet.visitRequest_replay query queryRead r s t labels hr hs ht hl

end Holant.Oracle.Modular.TerminalProjectors

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Many.Restart Pauli ClassicalSum.Cycle
  ClassicalSum.Cycle.Transition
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
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

omit [(x : X) → Fintype (J x)] in
/-- The numerical start key and the physical matrix-sector key have
identical sector labels and arise from the same paired lift. -/
theorem routeAnchor_rel_head (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s)
    (side : s.2 = false) :
    Option.Rel
      (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀
        (model x).model.place.A.subtype (model x).model.place.reduce
        (θ x).toRingHom Subtype.val_injective).reads
          (terminalFrame model ⟨x,(S x).formalWire s⟩).routeSpin
          (terminalFrame model ⟨x,(S x).formalWire s⟩).routeSpin))
      (some (j.val,j.val,Y (((terminalHead model ⟨x,(S x).formalWire s⟩).U.L.matrixSector i
        (heads.tag ⟨x,(S x).formalWire s⟩ j)).submatrix e₀ e₀)))
      (Data.routeAnchor heads.routeTable e₀ x s j.val) := by
  have live := heads.routeAnchor_live x s j e₀ i slot
  have nz : Data.routeProjector heads.routeTable e₀ x s j.val ≠ 0 := by
    by_contra zero
    simp [Data.routeAnchor,zero] at live
  rw [Data.routeAnchor,ite_eq_right nz]
  apply Option.Rel.some
  refine ⟨rfl,rfl,?_⟩
  have read := heads.supportedSlot_route ⟨x,(S x).formalWire s⟩ i j e₀
  rw [heads.supportedSlot_used] at read
  have eq : Data.routeProjector heads.routeTable e₀ x s j.val =
      (heads.R ⟨x,(S x).formalWire s⟩ j.val (slotNumber (model := model)
        ⟨x,(S x).formalWire s⟩ i)).submatrix e₀ e₀ := by
    unfold Data.routeProjector Data.formalSlotProjector routeTable
    rw [side,oriented_false,← slot,heads.guardedSlot_at]
  rwa [eq]

omit [(x : X) → Fintype (J x)] in
/-- The opposite end reads the transpose of the same physical slot,
with the dual paired chart. -/
theorem routeAnchor_rel_tail (x : X) (s : End ((S x).formalSize d))
    (j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩))
    (i : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I)
    (slot : slotNumber (model := model) ⟨x,(S x).formalWire s⟩ i = (S x).formalSlot s)
    (side : s.2 = true) :
    Option.Rel
      (Transferred ((Pauli.Route.Comparison.ofSpinFrames e₀
        (model x).model.place.A.subtype (model x).model.place.reduce
        (θ x).toRingHom Subtype.val_injective).reads
          (terminalFrame model ⟨x,(S x).formalWire s⟩).dual.routeSpin
          (terminalFrame model ⟨x,(S x).formalWire s⟩).dual.routeSpin))
      (some (j.val,j.val,Y ((((terminalHead model ⟨x,(S x).formalWire s⟩).U.L.matrixSector i
        (heads.tag ⟨x,(S x).formalWire s⟩ j))ᵀ).submatrix e₀ e₀)))
      (Data.routeAnchor heads.routeTable e₀ x s j.val) := by
  have live := heads.routeAnchor_live x s j e₀ i slot
  have nz : Data.routeProjector heads.routeTable e₀ x s j.val ≠ 0 := by
    by_contra zero
    simp [Data.routeAnchor,zero] at live
  rw [Data.routeAnchor,ite_eq_right nz]
  apply Option.Rel.some
  refine ⟨rfl,rfl,?_⟩
  have read := (heads.supportedSlot_holds_opposite ⟨x,(S x).formalWire s⟩ i j).toRoute e₀
  rw [heads.supportedSlot_used] at read
  have eq : Data.routeProjector heads.routeTable e₀ x s j.val =
      ((heads.R ⟨x,(S x).formalWire s⟩ j.val (slotNumber (model := model)
        ⟨x,(S x).formalWire s⟩ i))ᵀ).submatrix e₀ e₀ := by
    unfold Data.routeProjector Data.formalSlotProjector routeTable
    rw [side,oriented_true,← slot,heads.guardedSlot_at]
  rwa [eq]

end Holant.Oracle.Modular.TerminalProjectors
