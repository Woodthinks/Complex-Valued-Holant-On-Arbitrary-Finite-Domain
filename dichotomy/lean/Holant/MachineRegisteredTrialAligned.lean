import Holant.MachineRegisteredTrialHistory
import Holant.MachineRouteCycleOpenData

/-! A closed physical history names every source and target, including the return endpoint. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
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
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩



variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  {w : ℕ} (bound : (Fintype.card D) ≤ w) (pure : Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "site" => (heads.routeSite bound (fun x s t a =>
  heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,a⟩) x)
local notation "W" => (model x).model.scan.Selection

omit [(x : X) → Fintype (J x)] in
theorem trial_aligned (guide : Oracle.Tour.Guide ((S x).formalSize d) d)
    (π : Equiv.Perm (Fin (Fintype.card (D × D)) × Fin (Fintype.card (D × D))))
    (inh : ((site).batchRegrouped guide π).inhabited) (q : Fin guide.tickets.length) :
    let path := guide.routeAt q

    ∃ history : Pauli.Sites.Selection.NumberedHistory W (fun _ => rfl) path.steps,
      (∀ i : Fin (path.steps+2),routeFormalEnd (model := model) x (history.site i) =
        Oracle.Transfer.Local.cyclePosition path i) ∧
      history.site (Fin.last (path.steps+1)) = history.site 0 := by
  intro path
  obtain ⟨history,codes,returns⟩ := heads.trial_histories joint bound pure selected x guide π inh q
  refine ⟨history,?_,returns⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Oracle.Transfer.Local.cyclePosition_last,returns]
    exact codes 0
  · rw [Oracle.Transfer.Local.cyclePosition_cast]
    exact codes j

end Holant.Oracle.Modular.TerminalProjectors
