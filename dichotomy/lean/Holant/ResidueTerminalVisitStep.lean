import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot
import Holant.MachineRouteSlotSupport
import Holant.ClassicalRouteFaithful

/-! Every present compiled numerical visit has its actual endpoint
labels and a valid pure or reset step. -/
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


variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)

include large selectedStep in
omit [(x : X) → Fintype (J x)] in
theorem visit_compiled_step (q : Q) (key : Key d (Fintype.card (D × D)) (J q.origin))
    (present : heads.visitCompiled (heads.visitCompressedLive joint) pure selected q = some key) :
    key.1 = visitSource q ∧ key.2.1 = visitTarget q ∧
      Pauli.Route.StepAt
        (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) q.origin q.start (visitSource q))
        (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D) q.origin q.finish (visitTarget q))
        key.2.2 := by
  by_cases active : heads.visitOccupied (heads.visitCompressedLive joint) q
  · by_cases yes : pure q
    · have eq := heads.visit_compiled_pure (heads.visitCompressedLive joint) pure selected q ⟨active,yes⟩
      rw [present] at eq
      cases Option.some.inj eq
      exact selectedStep ⟨q,⟨active,yes⟩⟩
    · have eq := heads.visit_compiled_reset (heads.visitCompressedLive joint) pure selected q active yes
      rw [present] at eq
      cases Option.some.inj eq
      let row : heads.ActiveLiveVisit := ⟨⟨q,heads.visit_compressed_sectors_live joint q active.2⟩,active.1⟩
      let shape := heads.visitFullShape joint row
      let branch : VisitBranch.Input heads joint shape := ⟨row,rfl⟩
      have small (x : X) : d < p x := by
        have pos : 0 < d := Fintype.card_pos
        nlinarith [large x]
      let left := VisitBranch.sourceSlot heads joint shape branch small branch
      let right := VisitBranch.targetSlot heads joint shape branch small branch
      have leftBound : Fintype.card (VisitBranch.Letter (D := D) shape (VisitBranch.sourceAxis heads joint shape branch)) ≤ d := by
        have pos : 0 < d := Fintype.card_pos
        have h := ((VisitBranch.slotShape (D := D) shape (VisitBranch.sourceAxis heads joint shape branch).1)
          (VisitBranch.sourceAxis heads joint shape branch).2).isLt
        simp only [VisitBranch.Letter,JointFrame.ShapeLetter,Fintype.card_fin]
        omega
      have rightBound : Fintype.card (VisitBranch.Letter (D := D) shape (VisitBranch.targetAxis heads joint shape branch)) ≤ d := by
        have pos : 0 < d := Fintype.card_pos
        have h := ((VisitBranch.slotShape (D := D) shape (VisitBranch.targetAxis heads joint shape branch).1)
          (VisitBranch.targetAxis heads joint shape branch).2).isLt
        simp only [VisitBranch.Letter,JointFrame.ShapeLetter,Fintype.card_fin]
        omega
      let _ : ∀ i : VisitBranch.Axis (D := D) shape,Nonempty (VisitBranch.Letter (D := D) shape i) :=
        fun _ => ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
      have hp := left.support_of_large ((Nat.pow_le_pow_left leftBound 2).trans_lt (large q.origin))
      have hq := right.support_of_large ((Nat.pow_le_pow_left rightBound 2).trans_lt (large q.origin))
      refine ⟨rfl,rfl,0,False,?_⟩
      exact ⟨hp,hq,fun h => h.elim,fun _ => rfl⟩
  · have eq := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected q active
    rw [present] at eq
    cases eq

end Holant.Oracle.Modular.TerminalProjectors
