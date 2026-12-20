import Holant.ResidueTerminalVisitStep

/-! Keep the Boolean flag in the one-step identity. In the complement
of the pure predicate, only the two support projections are needed. -/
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
variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)


variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)
local notation "live" => (heads.visitCompressedLive joint)
local notation "P₀" => (fun q : Q => Data.routeProjector heads.routeTable num q.origin q.start (visitSource q))
local notation "Q₀" => (fun q : Q => Data.routeProjector heads.routeTable num q.origin q.finish (visitTarget q))

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

def SelectedPureSteps : Prop :=
  ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    ∃ M,Step (P₀ q.val) (Q₀ q.val) M (selected q).2.2 True

def chosenTransfer (q : Q) : Box box (J q.origin) :=
  if h : heads.visitOccupied live q ∧ pure q then (selected ⟨q,h⟩).2.2
  else Z (P₀ q) (Q₀ q)

variable (steps : heads.SelectedPureSteps joint pure selected)

omit [(x : X) → Fintype (J x)] in
include steps in
theorem compiled_chosen_key (q : Q) (active : heads.visitOccupied live q) :
    heads.visitCompiled live pure selected q = some (visitSource q,visitTarget q,
      heads.chosenTransfer joint pure selected q) := by
  by_cases h : pure q
  · let z : heads.VisitPure live pure := ⟨q,active,h⟩
    rw [heads.visit_compiled_pure live pure selected q z.property,chosenTransfer,dite_eq_left z.property]
    exact congrArg some (Prod.ext (steps z).1 (Prod.ext (steps z).2.1 rfl))
  · rw [heads.visit_compiled_reset live pure selected q active h,chosenTransfer,
      dite_eq_right (fun g => h g.2)]

omit [(x : X) → Fintype (J x)] in
include steps large in
theorem compiled_chosen_step (q : Q) (active : heads.visitOccupied live q) :
    ∃ M,Step (P₀ q) (Q₀ q) M (heads.chosenTransfer joint pure selected q) (pure q) := by
  by_cases h : pure q
  · let z : heads.VisitPure live pure := ⟨q,active,h⟩
    rw [propext (iff_true_intro h)]
    unfold chosenTransfer
    rw [dite_eq_left z.property]
    exact (steps z).2.2
  · have cmp : ∀ t,(selected t).1 = visitSource t.val ∧ (selected t).2.1 = visitTarget t.val ∧
        Pauli.Route.StepAt (P₀ t.val) (Q₀ t.val) (selected t).2.2 := by
      intro t
      obtain ⟨a,b,m,hstep⟩ := steps t
      exact ⟨a,b,m,True,hstep⟩
    obtain ⟨_,_,M,p,g⟩ := heads.visit_compiled_step joint large pure selected cmp q _
      (heads.visit_compiled_reset live pure selected q active h)
    refine ⟨0,g.start,g.finish,fun l => (h l).elim,?_⟩
    intro _
    rw [chosenTransfer,dite_eq_right (fun t => h t.2)]

end Holant.Oracle.Modular.TerminalProjectors
