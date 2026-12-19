import Holant.ResidueScanCode
import Holant.ResidueEmpiricalCoordinates
import Holant.ScalarOrderedModel

/-! Input-dependent normal models serve only as certificates for the
same numerical pages on a family of encoded residue graphs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent
open Many.Restart Pauli Pauli.Sites.Scan EmpiricalScan.NormalModel.Playback
open Channel.Filtration.Physical (Input)
open scoped Classical Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {K Ω : Type} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  (t : Physical.Input K D (ports G))

structure EvaluationModel where
  output : Physical.Input Ω D (ports G)
  model : EmpiricalScan.NormalModel (Many.ends G) b M L E output
  ordered : model.Ordered (graphScanPriority G b (Fintype.card D))
    (graphScanPriority_earlier G b (Fintype.card D))
  playback : model.Playback
  gauge : Physical.Group Ω (Many.Color G) D
  scale : Fin G.vertices → Ω
  scaleLive : ∀ v,scale v ≠ 0
  input : ∀ v, algebraMap K Ω ∘ t v = scale v •
    Local.action (Local.plain (Physical.atVertex (Many.ends G) gauge v * model.empiricalGauge v))
      (Descent.reduce model.place model.empiricalPrimal v)

omit [Fintype K] in
theorem exists_evaluation_model {p : ℕ}
    (h : Normalizes (fun _L [_] w =>
      ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M L E w,
        m.Ordered (graphScanPriority G b (Fintype.card D))
          (graphScanPriority_earlier G b (Fintype.card D))) t p)
    (live : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (_ : Algebra K k),
      Nonempty (EvaluationModel (G := G) (Ω := k) (b := b) (M := M) (L := L) (E := E) t) := by
  obtain ⟨k,field,closed,char,j,w,n,u,a,ordered,ha,actual⟩ := h.ordered_empirical_coordinates live
  let algebra := j.toAlgebra
  obtain ⟨P⟩ := n.exists_playback
  exact ⟨k,field,closed,char,algebra,⟨⟨w,n,ordered,P,u,a,ha,actual⟩⟩⟩

namespace EvaluationModel

variable {t} (m : EvaluationModel (G := G) (Ω := Ω) (b := b) (M := M) (L := L) (E := E) t)
  (A : (Fin G.edges × Bool) → Matrix D D K)

abbrev endTable (d : ℕ) := (Fin G.edges × Bool) → Page d D K
abbrev portsIndex := graphPortIndex (fun _ : Unit => G)
abbrev endsIndex := graphEndIndex (fun _ : Unit => G)

def portActive (r : Σ v,ports G v) : Matrix D D K := A (Many.ends G r)

abbrev numberedState (q : endTable (G := G) (D := D) (K := K) (Fintype.card D)) :
    Pages (ports G) D K (Fintype.card D) := q ∘ Many.ends G

def labelRows (q : endTable (G := G) (D := D) (K := K) (Fintype.card D)) :=
  (EmpiricalScan.NormalModel.Playback.labelBatch (n := m.model) t (portActive A) (portsIndex (G := G)) (numberedState q)).map
    (Page.Proposal.relabel (Many.ends G))

def cutRows (q : endTable (G := G) (D := D) (K := K) (Fintype.card D)) :=
  (EmpiricalScan.NormalModel.Playback.cutBatch (n := m.model) t (portActive A) (portsIndex (G := G)) (numberedState q)).map
    (Page.Proposal.relabel (Many.ends G))

def startPages : endTable (G := G) (D := D) (K := K) (Fintype.card D) :=
  fun r => Page.whole (A r ⊗ₖ A r)

def pages (j : ℕ) : endTable (G := G) (D := D) (K := K) (Fintype.card D) :=
  (fun q => Page.priorityAdvance (J := fun _ : Unit => Fin G.edges × Bool) (K := fun _ => K)
    (x := ()) q (m.labelRows A q) (m.cutRows A q))^[j] (startPages A)

omit [Fintype K] in
theorem pages_numbered (j : ℕ) :
    numberedState (m.pages A j) =
      EmpiricalScan.NormalModel.Playback.scanPages (n := m.model) t (portActive A) (portsIndex (G := G)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold pages EmpiricalScan.NormalModel.Playback.scanPages
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change _ = givenAdvance _ _ _
    let q := m.pages A j
    have move := Page.priorityAdvance_rename (K := fun _ : Unit => K) (E := D) (d := Fintype.card D) (fun _ : Unit => Many.ends G) () q (m.labelRows A q) (m.cutRows A q)
    have label : (m.labelRows A q).map (Page.Proposal.relabel (Many.ends G).symm) =
        EmpiricalScan.NormalModel.Playback.labelBatch (n := m.model) t (portActive A) (portsIndex (G := G)) (numberedState q) := by
      unfold labelRows
      rw [List.map_map]
      refine Eq.trans ?_ (List.map_id' _)
      apply List.map_congr_left
      intro p _
      cases p
      simp [Page.Proposal.relabel]
    have cut : (m.cutRows A q).map (Page.Proposal.relabel (Many.ends G).symm) =
        EmpiricalScan.NormalModel.Playback.cutBatch (n := m.model) t (portActive A) (portsIndex (G := G)) (numberedState q) := by
      unfold cutRows
      rw [List.map_map]
      refine Eq.trans ?_ (List.map_id' _)
      apply List.map_congr_left
      intro p _
      cases p
      simp [Page.Proposal.relabel]
    rw [label,cut] at move
    exact move.symm.trans (congrArg (givenAdvance _ _) ih)

variable (paired : ∀ a, let p := (Many.ends G).symm a
  let q := (Many.ends G).symm (a.1,!a.2)
  Images.Range (Physical.localFlatten t p.1 p.2) (A a) ∧
    Images.Range (Physical.localFlatten t q.1 q.2) (A a)ᵀ)

include paired in
omit [Fintype K] in
theorem initial_reads :
    ∀ r, (m.playback.frame m.gauge r).numeric.Holds m.model.place (algebraMap K Ω)
      (Controlled.conj (m.playback.src r).g (m.model.restart.sites.active r)) (portActive A r) := by
  apply m.playback.initial_active m.gauge m.scaleLive m.input
  intro r
  have h := paired (Many.ends G r)
  have pair := Many.Local.apply_other (Many.ends G) r
  unfold Many.opposite at pair
  rw [(Many.ends G).symm_apply_apply,← pair,(Many.ends G).symm_apply_apply] at h
  exact h

include paired in
theorem reachable (j : ℕ) :
    ∃ W₀ : m.model.restart.sites.Scan,
      W₀.selection.Scanned
        (m.model.restart.sites.observers
          (Pauli.Sites.Selection.filteredAt m.model.scan.r m.model.scan.w)
          (Sites.budget (Fintype.card D) b) (spectra D b) (ReplayOp.position D)) (ReplayOp.position D) ∧
      FramedRealizes m.model.place (algebraMap K Ω) (m.playback.frame m.gauge) W₀
        (numberedState (m.pages A j)) := by
  rw [m.pages_numbered]
  exact m.playback.scan_at m.gauge t m.scaleLive m.input _ (m.initial_reads A paired)
    (portsIndex (G := G)) m.ordered j

include paired in
theorem pages_terminal :
    FramedRealizes m.model.place (algebraMap K Ω) (m.playback.frame m.gauge) m.model.scan.terminal
      (numberedState (m.pages A (scanClock (D := D) (portsIndex (G := G))))) := by
  rw [m.pages_numbered]
  exact m.playback.scan_terminal m.gauge t m.scaleLive m.input _ (m.initial_reads A paired)
    (portsIndex (G := G)) m.ordered

end EvaluationModel
end Holant.Oracle.Modular
