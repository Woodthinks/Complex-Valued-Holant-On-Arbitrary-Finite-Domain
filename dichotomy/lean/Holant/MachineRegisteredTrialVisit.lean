import Holant.MachineRegisteredTrialExit
import Holant.MachineRegisteredTrialFrame
import Holant.ResidueTerminalPhysicalRequestLive
import Holant.ResidueTerminalVisitCompiled

/-! For every local physical label, the numbered key is read by the actual compiled visit. Vanishing rows, paired transport and trace resets follow the same physical choice. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

omit [(x : X) → Fintype (J x)]

local notation "W₀" => (model x).model.scan.Selection

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)
  (datum : heads.TrialDatum joint x)

local notation "f₀" => (datum.f)
local notation "hF₀" => (datum.flat)
local notation "native₀" => (datum.frame)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "tr₀" => (heads.visitCompiled live₀ pure₀ selected)
local notation "exit₀" => (trialExit (model := model) x)

variable (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (measured : heads.TrialMeasured joint selected x datum)

include large measured selectedStep in
theorem trial_visit_read (v : Fin (G x).vertices) (i j : (W₀).Positions v)
    (different : i ≠ j) (a : (W₀).LabelsAt v) :
    let s : (W₀).Formal := ⟨⟨v,i.1⟩,i.2⟩
    let t := (W₀).oppositeFormal (fun _ => rfl) ⟨⟨v,j.1⟩,j.2⟩
    let visit : NumberedVisit W₀ (fun _ => rfl) s t := ⟨v,i,j,different,rfl,rfl⟩
    Option.Rel (Transferred (read₀ (native₀ s) (native₀ t)))
      ((visit.named name₀ H₀ hF₀).key a)
      (tr₀ (heads.physicalVisitRequest x ((W₀).point v a i) a j)) := by
  let u := (W₀).point v a i
  let y := exit₀ v j a
  let q := heads.physicalVisitRequest x u a j
  have live : heads.visitOccupied live₀ q ↔ (W₀).ketAt f₀ v a ≠ 0 := by
    have ok := datum.live v i j a
    exact ⟨fun h => ok.mp h.2,fun h =>
      ⟨heads.physicalVisitRequest_active x u a j rfl different,ok.mpr h⟩⟩
  dsimp only
  by_cases occupied : heads.visitOccupied live₀ q
  · obtain ⟨c,_,hc⟩ := (hF₀).ready v
    have ready := hc a (live.mp occupied)
    obtain ⟨A,step⟩ := visitRows_step H₀ hF₀ (fun _ => rfl) v i j different a ready
    change ClassicalSum.Cycle.Transition.Step ((W₀).pointSpace u) ((W₀).pointSpace y) A ((W₀).transition f₀ v i j a)
        (ready.Bond i j) at step
    have source : visitSource q = (heads.encodePoint x u).2 :=
      heads.physicalVisitRequest_source_point x u a j rfl
    have endpoint : (q.finish,visitTarget q) = heads.encodePoint x y :=
      heads.trial_exit_encoded x v i j a
    have target : visitTarget q = (heads.encodePoint x y).2 := congrArg Prod.snd endpoint
    rw [NumberedVisit.named_key_live (he := fun _ => rfl) name₀ H₀ hF₀ v i j different a _ rfl (Pauli.Route.map_live step)]
    by_cases paired : pure₀ q
    · have h := And.intro occupied paired
      rw [heads.visit_compiled_pure live₀ pure₀ selected q h]
      apply Option.Rel.some
      exact ⟨((selectedStep ⟨q,h⟩).1.trans source).symm,
        ((selectedStep ⟨q,h⟩).2.1.trans target).symm,measured v i j different a h⟩
    · have mixed : ¬ready.Bond i j :=
        fun h => paired (datum.paired v i j a _ ready h)
      rw [heads.visit_compiled_reset live₀ pure₀ selected q occupied paired,step.product mixed]
      apply Option.Rel.some
      refine ⟨source.symm,target.symm,?_⟩
      have hits : (q.start,visitSource q) = heads.encodePoint x u := Prod.ext rfl source
      have reset := heads.datum_reset_read joint x large datum u y
      rw [← hits,← endpoint] at reset
      exact reset
  · have dead := not_ne_iff.mp (mt live.mpr occupied)
    rw [NumberedVisit.named_key_dead (he := fun _ => rfl) name₀ H₀ hF₀ v i j different a dead,
      heads.visit_compiled_absent live₀ pure₀ selected q occupied]
    exact .none

end Holant.Oracle.Modular.TerminalProjectors
