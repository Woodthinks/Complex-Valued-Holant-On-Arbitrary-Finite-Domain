import Holant.ResidueEmpiricalPlayback
import Holant.MachineScanBootstrap

/-! Local certificates on the actual numerical pages. The temporary
incidence corrections are used only inside a probe. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Oracle.Chart Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open Pauli.Sites.Scan Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical Kronecker

variable {C D W k K : Type} {I : W → Type} [Field k] [Field K] [Algebra K k]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} {n : NormalModel pin b M L extra y}
  {P : n.Playback} (u : Physical.Group k C D) {t : Input K D I}

local notation "f" => filteredAt n.scan.r n.scan.w
local notation "d" => Fintype.card D
local notation "budget" => Sites.budget (Fintype.card D) b

variable {S : n.restart.sites.Scan} {pages : Pages I D K (Fintype.card D)} {r : Σ v,I v}
  (Q : P.Probe r)
  {a : W → k} (live : ∀ w,a w ≠ 0)
  (actual : ∀ w, algebraMap K k ∘ t w = a w •
    Local.action (Local.plain (Physical.atVertex pin u w * n.empiricalGauge w))
      (reduce n.place n.empiricalPrimal w))

def Probe.localFrame (i : I r.1) : ChartFrame D D k :=
  ⟨Q.view i,(P.basis u ⟨r.1,i⟩).after (n.empiricalGauge r.1 i)⟩

theorem Probe.localFrame_target :
    Q.localFrame u r.2 = (P.frame u r).after (n.empiricalGauge r.1 r.2) := by
  unfold Probe.localFrame ChartFrame.after Playback.frame
  rw [Q.target,Sigma.eta]

theorem Probe.depicts (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages)
    (i : I r.1) :
    FramedDepicts n.place (algebraMap K k) (Q.localFrame u i) (S.slot ⟨r.1,i⟩) (pages ⟨r.1,i⟩) := by
  have h₀ := (h ⟨r.1,i⟩).after (n.empiricalGauge r.1 i) (P.gate_commutes ⟨r.1,i⟩ (S.slot ⟨r.1,i⟩).U)
  refine ⟨h₀.count,?_,?_⟩
  · unfold ChartFrame.Holds
    dsimp only [Probe.localFrame]
    rw [Q.gate i (S.slot ⟨r.1,i⟩).U ∅]
    exact h₀.copy
  · intro j k eq
    unfold ChartFrame.Holds
    dsimp only [Probe.localFrame]
    rw [Q.gate i (S.slot ⟨r.1,i⟩).U {j}]
    exact h₀.cell j k eq

theorem Probe.grid_read (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages)
    (mask : Finset (Positions (S.selection.grids r.1))) (l : I r.1 → List (Fin d))
    (nodup : ∀ i,(l i).Nodup)
    (key : ∀ i, Depicts.portion (S.slot ⟨r.1,i⟩) (l i) = subset (S.selection.grids r.1) mask i) :
    ((BasisMap.product fun i => (Q.localFrame u i).numeric).pair
      (BasisMap.product fun i => (Q.localFrame u i).numeric)).Holds n.place (algebraMap K k)
      (Controlled.conj ((View.portProduct Q.view).pair (View.portProduct Q.view)).g
        ((grid (S.selection.grids r.1)).gate mask))
      (BasisMap.vertexGate fun i => (pages ⟨r.1,i⟩).mask (l i)) := by
  have reads (i : I r.1) : (Q.localFrame u i).Holds n.place (algebraMap K k)
      ((S.selection.grids r.1 i).gate (subset (S.selection.grids r.1) mask i))
      ((pages ⟨r.1,i⟩).mask (l i)) :=
    key i ▸ (Q.depicts u h i).mask (l i) (nodup i)
  exact (operator (S.selection.grids r.1) mask).symm ▸ ChartFrame.vertexGate (Q.localFrame u) reads

private theorem subset_member (v : W) (s : Finset (Positions (S.selection.grids v)))
    (i : I v) (j : (S.selection.grids v i).I) :
    j ∈ subset (S.selection.grids v) s i ↔ (⟨i,j⟩ : Positions (S.selection.grids v)) ∈ s := by
  simp [subset]

theorem Probe.empty_grid (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages) :
    ((BasisMap.product fun i => (Q.localFrame u i).numeric).pair
      (BasisMap.product fun i => (Q.localFrame u i).numeric)).Holds n.place (algebraMap K k)
      (Controlled.conj ((View.portProduct Q.view).pair (View.portProduct Q.view)).g
        ((grid (S.selection.grids r.1)).gate ∅))
      (BasisMap.vertexGate fun i : I r.1 => (pages ⟨r.1,i⟩).copy) := by
  have reads := Q.grid_read u h ∅ (fun _ => []) (fun _ => List.nodup_nil) (by
    intro i
    ext j
    rw [Depicts.in_portion]
    exact ⟨fun ⟨_,hl,_⟩ => False.elim (List.not_mem_nil hl),fun hz =>
      False.elim (Finset.notMem_empty _ ((subset_member (S:=S) r.1 ∅ i j).mp hz))⟩)
  simp only [Page.mask,List.map_nil,List.prod_nil,Matrix.one_mul] at reads
  exact reads

theorem Probe.single_grid (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages)
    (j : (S.slot r).U.L.I) (k₀ : Fin d) (tag : k₀.val = (S.slot r).tag j) :
    ((BasisMap.product fun i => (Q.localFrame u i).numeric).pair
      (BasisMap.product fun i => (Q.localFrame u i).numeric)).Holds n.place (algebraMap K k)
      (Controlled.conj ((View.portProduct Q.view).pair (View.portProduct Q.view)).g
        ((grid (S.selection.grids r.1)).gate {⟨r.2,j⟩}))
      (BasisMap.vertexGate fun i : I r.1 =>
        (pages ⟨r.1,i⟩).mask (if i = r.2 then [k₀] else [])) := by
  apply Q.grid_read u h
  · intro i
    split <;> simp
  intro i
  ext l
  rw [Depicts.in_portion]
  have mem : l ∈ subset (S.selection.grids r.1) {⟨r.2,j⟩} i ↔
      (⟨i,l⟩ : S.selection.Positions r.1) = ⟨r.2,j⟩ :=
    (subset_member (S:=S) r.1 {⟨r.2,j⟩} i l).trans Finset.mem_singleton
  refine Iff.trans ?_ mem.symm
  by_cases e : i = r.2
  · subst i
    simp only [ite_true,List.mem_singleton,exists_eq_left]
    constructor
    · intro l₀
      exact congrArg (Sigma.mk r.2) ((S.slot r).distinct (l₀.symm.trans tag))
    · intro hr
      exact tag.trans (congrArg (S.slot r).tag (eq_of_heq (Sigma.mk.inj hr).2)).symm
  · rw [ite_eq_right e]
    exact ⟨fun ⟨_,hl,_⟩ => False.elim (List.not_mem_nil hl),fun h => False.elim (e (congrArg Sigma.fst h))⟩

variable {active : (Σ v,I v) → Matrix D D K}
  (initial : ∀ p,(P.frame u p).numeric.Holds n.place (algebraMap K k)
    (Controlled.conj (P.src p).g (n.restart.sites.active p)) (active p))

include initial in
theorem Probe.active_read :
    (Q.localFrame u r.2).numeric.Holds n.place (algebraMap K k)
      (Controlled.conj (Q.view r.2).g (n.restart.sites.active r)) (active r) := by
  rw [Q.localFrame_target u,Q.target]
  exact (initial r).add_commuting_change _ (P.active_commutes r (n.scan.initial.slot r).U)

variable (checked : S.selection.Scanned
    (Sites.observers n.restart.sites (filteredAt n.scan.r n.scan.w) (Sites.budget (Fintype.card D) b) (spectra D b) (ReplayOp.position D)) (ReplayOp.position D))

include Q live actual initial checked in
theorem Probe.label [Fintype K]
    (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages) :
    ∃ R : FramedLabelRead n.place (algebraMap K k) (P.frame u) S f pages r,
      Nonempty (LabelData budget (readOne (Local I (fun _ => D) r.1) r.2) k
        (BasisMap.vertexGate fun i : I r.1 => (pages ⟨r.1,i⟩).copy) (t r.1) (active r) R.copy) := by
  let _ : CharP k n.p := n.characteristic
  let H := Sites.Observes.gather n.restart.sites f budget (spectra D b) (ReplayOp.position D)
  have hbudget := (max_lt_iff.mp n.conditions.scanBound).1
  have hdim := (max_lt_iff.mp n.conditions.bound).1
  have data := P.probeLocal u live actual Q
  obtain ⟨M,data₀,next,test⟩ := label_run_in_chart n.restart.valid n.scan.prepared checked
    n.conditions.spectral Q.view Q.unitary Q.unitPhase data (Q.active_read u initial)
    (Q.empty_grid u h) ((Q.depicts u h r.2).copy) H hbudget hdim
  let lr := (checked.labels n.restart.valid n.scan.prepared H r.1 r.2).1
  let new := Sites.Numbered.atomic n.restart.valid (R := ReplayOp.position D) lr (H.full r)
  have copy : (Q.localFrame u r.2).Holds n.place (algebraMap K k)
      (Register.control (named (branchSupport (S.selection.E r.1) (f r.1) r.2))
        (named (branchSupport (S.selection.E r.1) (f r.1) r.2))) M := next
  rw [Q.localFrame_target u] at copy
  have fresh : FramedDepicts n.place (algebraMap K k)
      ((P.frame u r).after (n.empiricalGauge r.1 r.2)) new (Page.whole («d» := d) M) :=
    FramedDepicts.reset n.restart.valid lr (H.full r) copy
  have back := (fresh.before _ (P.gate_commutes r new.U)).copy
  rw [Grid.empty] at back
  exact ⟨⟨M,back,test⟩,data₀⟩

include Q live actual initial checked in
theorem Probe.cut
    (h : FramedRealizes n.place (algebraMap K k) (P.frame u) S pages)
    (full : S.selection.FullAt f)
    (layout : Layout n.restart.sites b d) (j : (S.slot r).U.L.I) (m : Finset (Fin b × Fin d))
    (ht : (⟨r.2,j⟩ : S.selection.Positions r.1) ∉ layout.mask S r.1 m)
    (E : S.Entry (Sites.observers n.restart.sites (filteredAt n.scan.r n.scan.w) (Sites.budget (Fintype.card D) b) (spectra D b) (ReplayOp.position D)) (ReplayOp.position D)
      f r.1 r.2 j (layout.mask S r.1 m) ht) :
    let k₀ := layout.label S (p := r) j
    let C := BasisMap.vertexGate fun i : I r.1 => (pages ⟨r.1,i⟩).copy
    let T := BasisMap.vertexGate fun i : I r.1 => (pages ⟨r.1,i⟩).mask (if i = r.2 then [k₀] else [])
    let U := BasisMap.vertexGate fun i : I r.1 => (pages ⟨r.1,i⟩).mask (maskAddresses layout m i)
    ∃ M : Page.Copy D K,
      Observed d (Purify.array (readOne (Local I (fun _ => D) r.1) r.2) C T U (t r.1)) (active r) M ∧
      (E.Strict ↔ (pages r).copy ≠ M * M ∨ signal (pages r).copy ((pages r).cell k₀) M ≠ 0) ∧
      ∀ V₀, E.NewSlot n.restart.valid (Sites.Observes.gather n.restart.sites f budget (spectra D b) (ReplayOp.position D))
        checked V₀ → FramedDepicts n.place (algebraMap K k) (P.frame u r) V₀
          (if (pages r).copy ≠ M * M then Page.whole (M * M) else (pages r).split k₀ M) := by
  let _ : CharP k n.p := n.characteristic
  let O := Sites.Observes.gather n.restart.sites f budget (spectra D b) (ReplayOp.position D)
  let k₀ := layout.label S (p := r) j
  have hdim := (max_lt_iff.mp n.conditions.bound).1
  have hsq := (max_lt_iff.mp (max_lt_iff.mp n.conditions.scanBound).2).1
  have hsep := (max_lt_iff.mp (max_lt_iff.mp n.conditions.scanBound).2).2
  have slot := (Q.depicts u h r.2).cell j k₀ rfl
  have mask := Q.grid_read u h (layout.mask S r.1 m) (maskAddresses layout m)
    (fun _ => (List.nodup_finRange _).filter _) (mask_addresses_match (U := S) layout m)
  obtain ⟨M,obs,exchange,copy,grow,strict⟩ := E.cut_run_in_chart n.restart.valid
    n.scan.prepared checked n.conditions.spectral Q.view Q.unitary Q.unitPhase (P.probeLocal u live actual Q)
    (Q.active_read u initial) (Q.empty_grid u h) ((Q.depicts u h r.2).copy)
    full le_rfl (Multiplicity.large n.p hsep) hdim hsq
    (Q.single_grid u h j k₀ rfl) mask slot
  refine ⟨M,obs,strict,fun V₀ new => ?_⟩
  have hcopy : (Q.localFrame u r.2).Holds n.place (algebraMap K k)
      (Register.control (MatchedSpace.block E.M) (MatchedSpace.block E.M)) (M * M) := copy
  have hex : (Q.localFrame u r.2).Holds n.place (algebraMap K k) (Center.exchangeGate E.M) M := exchange
  have old := Q.depicts u h r.2
  rw [Q.localFrame_target u] at old hcopy hex
  exact (E.framed_cut_page (a := fun z => (P.frame u z).after (n.empiricalGauge z.1 z.2))
    (k := k₀) (q := pages) n.restart.valid O checked old rfl new hex hcopy grow).before _
    (P.gate_commutes r V₀.U)

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
