import Holant.MachineFibreSupported
import Holant.MachineFibreChosenActive
import Holant.MachineFibreChosenTransfer
import Holant.MachineFibrePureCycles

/-! Assemble global route reads on an occupied selection. A repeated
site always uses its original row because the choice is fixed. -/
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
variable {w : ℕ} (bound : Fintype.card D ≤ w) [∀ x,DecidableEq (J x)]
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)


variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)
local notation "live" => (heads.visitCompressedLive joint)

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "A" => {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q}
local notation "guide₀" => (heads.pointGuide live pure)
local notation "site₀" => (heads.routeSite bound (fun x s t a => heads.visitCompiled live pure selected ⟨x,s,t,a⟩))
local notation "root" => (fun q : A => q.val.1)
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound q.val)
local notation "ends" => (fun q : A => Data.FormalEnd (S (root q)) d)
local notation "query₀" => (fun q : A => heads.chosenVisit (root q) (pick q))
local notation "chosen₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound q.val)

def rowLabel (q : A) (s : ends q) := pick q ((S (root q)).formalWire s)
def rowSector (q : A) (s : ends q) := Data.routeProjector heads.routeTable num (root q) s (heads.rowLabel bound joint q s)
def rowTransfer (q : A) (s t : ends q) := heads.chosenTransfer joint pure selected (query₀ q s t)
def rowPure (q : A) (s t : ends q) := heads.pointRule live pure (root q)
  (s,heads.rowLabel bound joint q s) (t,heads.rowLabel bound joint q t)

def RowAgreement (q : A) : Prop := ∀ s t,heads.visitOccupied live (query₀ q s t) →
  (pure (query₀ q s t) ↔ heads.rowPure bound joint pure q s t)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem row_occupied (q : A) (s t : ends q)
    (h : ∃ u v,(guide₀ (root q)).go u = some v ∧ u.1 = s ∧ v.1 = t) :
    heads.visitOccupied live (query₀ q s t) :=
  ⟨heads.chosen_visit_active (root q) (pick q) live pure s t h (chosen₀ q),
    heads.chosen_visit_live bound joint q s t⟩

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem row_start (q : A) (s : ends q) (hs : Oracle.Transfer.Local.departure (guide₀ (root q)) s) :
    (site₀ (root q)).enter s q.val.2 = some (heads.rowLabel bound joint q s,heads.rowLabel bound joint q s,
      Y (heads.rowSector bound joint q s)) := by
  obtain ⟨u,v,h,eq⟩ := hs
  have nz := (heads.row_occupied bound joint pure q s v.1 ⟨u,v,h,eq,rfl⟩).1.2.1
  rw [heads.chosenVisit_source] at nz
  change Data.routeAnchor heads.routeTable num (root q) s (heads.rowLabel bound joint q s) = _
  change Data.routeProjector heads.routeTable num (root q) s (heads.rowLabel bound joint q s) ≠ 0 at nz
  rw [Data.routeAnchor,ite_eq_right nz]
  rfl

variable (steps : heads.SelectedPureSteps joint pure selected)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
include steps in
theorem row_action (q : A) (s t : ends q)
    (h : ∃ u v,(guide₀ (root q)).go u = some v ∧ u.1 = s ∧ v.1 = t) :
    (site₀ (root q)).action s t q.val.2 = some (heads.rowLabel bound joint q s,heads.rowLabel bound joint q t,
      heads.rowTransfer bound joint pure selected q s t) := by
  have active := heads.row_occupied bound joint pure q s t h
  have result := heads.compiled_chosen_key joint pure selected steps (query₀ q s t) active
  rw [heads.chosenVisit_source,heads.chosenVisit_target (root q) (pick q) s t active.1.1] at result
  exact result

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
include steps large in
theorem row_step (q : A) (agree : heads.RowAgreement bound joint pure q) (s t : ends q)
    (h : ∃ u v,(guide₀ (root q)).go u = some v ∧ u.1 = s ∧ v.1 = t) :
    ∃ M,Step (heads.rowSector bound joint q s) (heads.rowSector bound joint q t) M
      (heads.rowTransfer bound joint pure selected q s t) (heads.rowPure bound joint pure q s t) := by
  have active := heads.row_occupied bound joint pure q s t h
  have result := heads.compiled_chosen_step joint large pure selected steps (query₀ q s t) active
  dsimp only at result
  rw [heads.chosenVisit_source,heads.chosenVisit_target (root q) (pick q) s t active.1.1,agree s t active] at result
  exact result

def rowVisits (step : heads.SelectedPureSteps joint pure selected)
    (size : ∀ x,d ^ 2 < p x)
    (q : A) (agree : heads.RowAgreement bound joint pure q) :
    ActualVisits ((site₀ (root q)).completeAnchors (guide₀ (root q))
      (heads.rowLabel bound joint q) (heads.rowSector bound joint q)) (guide₀ (root q)) q.val.2 :=
  (site₀ (root q)).selectedVisits (guide₀ (root q)) (heads.rowLabel bound joint q)
    (heads.rowSector bound joint q) q.val.2 (heads.rowTransfer bound joint pure selected q)
    (heads.rowPure bound joint pure q)
    (Data.TerminalAlphabet.independent_supported heads.P bound heads.routeTable num
      (fun x s t a => heads.visitCompiled live pure selected ⟨x,s,t,a⟩) (root q) q.val.2)
    (heads.row_start bound joint pure selected q) (heads.row_action bound joint pure selected step q)
    (heads.row_step bound joint size pure selected step q agree)

end Holant.Oracle.Modular.TerminalProjectors
