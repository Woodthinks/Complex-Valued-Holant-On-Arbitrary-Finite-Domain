import Holant.ResidueScanNumeric

/-! Each numerical batch realizes the corresponding ordered geometric
round, with the same first enabled label or cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Oracle.Chart Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open Pauli.Sites.Scan Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical Kronecker

variable {C D W k K : Type} {I : W → Type} [Field k] [Field K] [Algebra K k] [Fintype K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} {n : NormalModel pin b M L extra y}
  (P : n.Playback) (u : Physical.Group k C D) (t : Input K D I)

local notation "f" => filteredAt n.scan.r n.scan.w
local notation "d" => Fintype.card D
local notation "budget" => Sites.budget (Fintype.card D) b
local notation "Obs" => Sites.observers n.restart.sites f budget (spectra D b) (ReplayOp.position D)
local notation "gathered" => Sites.Observes.gather n.restart.sites f budget (spectra D b) (ReplayOp.position D)

variable {a : W → k} (live : ∀ w,a w ≠ 0)
  (actual : ∀ w, algebraMap K k ∘ t w = a w •
    Local.action (Local.plain (Physical.atVertex pin u w * n.empiricalGauge w))
      (reduce n.place n.empiricalPrimal w))
  (A : (Σ v,I v) → Matrix D D K)
  (initial : ∀ p,(P.frame u p).numeric.Holds n.place (algebraMap K k)
    (Controlled.conj (P.src p).g (n.restart.sites.active p)) (A p))
  (order : Oracle.Index (fun _ : Unit => Σ v,I v))

abbrev scanLayout : Layout n.restart.sites b d :=
  numberedLayout (N := n.restart.sites) order (n.restart.scanLayout n.scan.arity).port (fun _ => le_rfl)

def labelBatch (q : Pages I D K d) : List (Page.Proposal (Σ v,I v) D K d) :=
  (Page.labelAddresses order b d ()).map fun r => numericLabel (Ω := k) (n := budget) n.restart.sites.σ q t A r.1

def cutQuery (q : Pages I D K d) (r : Query I b d) : Page.Proposal (Σ v,I v) D K d :=
  match r.2 with
  | none => ⟨false,r.1,n.restart.sites.σ r.1,q r.1⟩
  | some (j,m) => numericCut (n.restart.scanLayout n.scan.arity).port n.restart.sites.σ q t A r.1 j m

def cutBatch (q : Pages I D K d) : List (Page.Proposal (Σ v,I v) D K d) :=
  (Page.cutAddresses order b d ()).map (cutQuery (n := n) t A q)

variable {W₀ : n.restart.sites.Scan} {q : Pages I D K (Fintype.card D)}
  (checked : W₀.selection.Scanned (Sites.observers n.restart.sites (filteredAt n.scan.r n.scan.w) (Sites.budget (Fintype.card D) b) (spectra D b) (ReplayOp.position D)) (ReplayOp.position D))
  (h : FramedRealizes n.place (algebraMap K k) (P.frame u) W₀ q)

include live actual initial checked h in
theorem label_cert (r : Σ v,I v) :
    ∃ c : FramedLabelRead n.place (algebraMap K k) (P.frame u) W₀ f q r,
      Nonempty (LabelData budget (readOne (Local I (fun _ => D) r.1) r.2) k
        (copyInput q r.1) (t r.1) (A r) c.copy) ∧
      numericLabel (Ω := k) (n := budget) n.restart.sites.σ q t A r = c.proposal := by
  obtain ⟨Q⟩ := P.exists_probe r
  obtain ⟨R,data⟩ := Q.label u live actual initial checked h
  refine ⟨R,data,?_⟩
  unfold numericLabel FramedLabelRead.proposal
  have eq : Page.computedLabel budget r.2 (copyInput q r.1) (t r.1) (A r) = R.copy :=
    Page.computedLabel_spec data
  rw [eq]

include live actual initial checked h in
omit [Fintype K] in
theorem cut_cert (full : W₀.selection.FullAt f) (L₀ : W₀.Ledger Obs (ReplayOp.position D) f)
    (r : Query I b d) :
    ∃ c : FramedCutRead n.restart.valid gathered checked n.place (algebraMap K k) (P.frame u)
      L₀ (scanLayout (n := n) order) r,
      c.proposal = cutQuery (n := n) t A q r := by
  rcases r with ⟨r,_|⟨j,m⟩⟩
  · refine ⟨⟨_,rfl,rfl,?_,?_⟩,rfl⟩
    · constructor
      · simp
      · rintro ⟨_,_,he,_,_⟩
        simp at he
    · intro _ _ absurd
      simp at absurd
  let T := scanLayout (n := n) order
  have valid := validCut_iff (T := T) (q := q) (k := j) (m := m) (h r).count
  by_cases on : validCut T.port q r j m
  · obtain ⟨i,e,notin⟩ := valid.mp on
    subst j
    let E := L₀ r.1 r.2 i (T.mask W₀ r.1 m) notin
    obtain ⟨Q⟩ := P.exists_probe r
    obtain ⟨M,obs,test,fresh⟩ := Q.cut u live actual initial checked h full T i m notin E
    let j := T.label W₀ (p := r) i
    have calcM : Page.computedCut d r.2 (copyInput q r.1) (singleInput q r j)
        (maskInput T.port q r.1 m) (t r.1) (A r) = M := Page.computedCut_spec obs
    let c := Page.cutProposal (X := Unit) (fun _ => q r) (fun _ => r) (fun _ => n.restart.sites.σ r)
      (fun _ => j) (fun _ => M) ()
    refine ⟨⟨c,rfl,rfl,?_,?_⟩,?_⟩
    · simp only [c,Page.cutProposal,decide_eq_true_eq]
      constructor
      · exact fun h => ⟨i,m,rfl,notin,test.mpr h.2⟩
      · rintro ⟨i',m',he,h',step⟩
        obtain ⟨hj,rfl⟩ := Prod.mk.inj (Option.some.inj he)
        have eq : i = i' := (W₀.slot r).distinct (congrArg Fin.val hj)
        subst i'
        exact ⟨on.1,test.mp step⟩
    · intro i' m' he ht V next
      obtain ⟨hj,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have eq : i = i' := (W₀.slot r).distinct (congrArg Fin.val hj)
      subst i'
      exact fresh V next
    · change c = numericCut T.port n.restart.sites.σ q t A r j m
      unfold numericCut
      rw [ite_eq_left on,calcM]
  · let c : Page.Proposal (Σ v,I v) D K d := ⟨false,r,n.restart.sites.σ r,q r⟩
    refine ⟨⟨c,rfl,rfl,?_,?_⟩,?_⟩
    · constructor
      · simp [c]
      · rintro ⟨i,m',he,ht,_⟩
        obtain ⟨hj,rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact (on (valid.mpr ⟨i,hj,ht⟩)).elim
    · intro i m' he ht
      obtain ⟨hj,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact (on (valid.mpr ⟨i,hj,ht⟩)).elim
    · change c = numericCut T.port n.restart.sites.σ q t A r j m
      unfold numericCut
      rw [ite_eq_right on]

include live actual initial in
theorem reads_ordered :
    FramedReads (H := n.restart.valid) (ha := gathered) (a := P.frame u)
      (π := n.place) (ρ := algebraMap K k) order (n.restart.scanLayout n.scan.arity).port
      (fun _ => le_rfl) (labelBatch (n := n) t A order) (cutBatch (n := n) t A order) := by
  refine ⟨?_,?_⟩
  · intro W₀ q checked h
    choose R data eq using fun r => P.label_cert u t live actual A initial checked h r
    exact ⟨R,congrArg (List.map · (Page.labelAddresses order b d ())) (funext fun r => eq r.1)⟩
  · intro W₀ q checked h none L₀
    have noLabel (r : Σ v,I v) : ¬ W₀.More f r := by
      intro more
      obtain ⟨R,_,eq⟩ := P.label_cert u t live actual A initial checked h r
      have mem : R.proposal ∈ labelBatch (n := n) t A order q := List.mem_map.mpr
        ⟨(r,Option.none),Page.all_label_addresses order b d () r,eq⟩
      exact List.find?_eq_none.mp none _ mem (R.proposal_enabled.mpr more)
    have full : W₀.selection.FullAt f := fun v i =>
      (checked.labels n.restart.valid n.scan.prepared gathered v i).2.resolve_left (noLabel ⟨v,i⟩)
    choose R eq using fun r => P.cut_cert u t live actual A initial order checked h full L₀ r
    exact ⟨R,congrArg (List.map · (Page.cutAddresses order b d ())) (funext fun r => (eq r).symm)⟩

include live actual initial checked h in
omit [Fintype K] in
theorem cut_observed (full : W₀.selection.FullAt f)
    (L₀ : W₀.Ledger Obs (ReplayOp.position D) f)
    (r : Σ v,I v) (j : Fin d) (m : Finset (Fin b × Fin d))
    (guard : validCut (scanLayout (n := n) order).port q r j m) :
    let T := scanLayout (n := n) order
    let C₀ := copyInput q r.1
    let T₀ := singleInput q r j
    let U₀ := maskInput T.port q r.1 m
    Observed d (Purify.array (readOne (Local I (fun _ => D) r.1) r.2) C₀ T₀ U₀ (t r.1)) (A r)
      (Page.computedCut d r.2 C₀ T₀ U₀ (t r.1) (A r)) := by
  let T := scanLayout (n := n) order
  obtain ⟨i,e,notin⟩ := (validCut_iff (T := T) (q := q) (k := j) (m := m) (h r).count).mp guard
  subst j
  let E := L₀ r.1 r.2 i (T.mask W₀ r.1 m) notin
  obtain ⟨Q⟩ := P.exists_probe r
  obtain ⟨M,obs,_,_⟩ := Q.cut u live actual initial checked h full T i m notin E
  have eq : Page.computedCut d r.2 (copyInput q r.1) (singleInput q r (T.label W₀ (p := r) i))
      (maskInput T.port q r.1 m) (t r.1) (A r) = M := Page.computedCut_spec obs
  dsimp only
  rw [eq]
  exact obs

include live actual initial checked h in
theorem full_of_absent_labels (none : (labelBatch (n := n) t A order q).find? Page.Proposal.enabled = none) :
    W₀.selection.FullAt f := by
  intro v i
  refine (checked.labels n.restart.valid n.scan.prepared gathered v i).2.resolve_left ?_
  intro more
  obtain ⟨R,_,eq⟩ := P.label_cert u t live actual A initial checked h ⟨v,i⟩
  have mem : R.proposal ∈ labelBatch (n := n) t A order q := List.mem_map.mpr
    ⟨(⟨v,i⟩,Option.none),Page.all_label_addresses order b d () ⟨v,i⟩,eq⟩
  exact List.find?_eq_none.mp none _ mem (R.proposal_enabled.mpr more)

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
