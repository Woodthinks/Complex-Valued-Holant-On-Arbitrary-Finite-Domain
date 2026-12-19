import Holant.MachineScanFramedPage
import Holant.MachineScanGivenPath

/-! Replay the ordered scan using the integral lifts in the playback chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Channel Cook.Directed Oracle.Chart.Transfer
open Conditional Replay Slot Change Assembly Filtration.Spectra Slot.Array Descent
open scoped Classical

private theorem find_first {Q : Type} {p : Q → Prop} [DecidablePred p]
    {key : Q → ℕ} {l : List Q} {a : Q} (order : l.Pairwise (fun a b => key a < key b))
    (mem : a ∈ l) (first : First key p a) : l.find? (fun t => decide (p t)) = some a := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    by_cases hb : p b
    · have he : a = b := (List.mem_cons.mp mem).resolve_right
        (fun h => (before a h).not_ge (first.2 b hb))
      subst a
      simp [hb]
    · have hm := (List.mem_cons.mp mem).resolve_left (fun h => hb (h ▸ first.1))
      simp [hb,ih tail hm]

variable {α C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D} {n : ℕ} {Z : Set ℂ}
  {π : Place Ω} {ρ : K →+* Ω} {a : (Σ v, I v) → ChartFrame D E Ω} {b d : ℕ}

structure FramedLabelRead (π : Place Ω) (ρ : K →+* Ω) (a : (Σ v, I v) → ChartFrame D E Ω)
    (W : N.Scan) (f : ∀ v, Config (Local I (fun _ => D) v) → ℂ) (q : Pages I E K d) (p : Σ v, I v) where
  copy : Page.Copy E K
  read : (a p).Holds π ρ
    (Register.control (named (branchSupport (W.selection.E p.1) (f p.1) p.2))
      (named (branchSupport (W.selection.E p.1) (f p.1) p.2))) copy
  enabled : W.More f p ↔ (q p).copy ≠ copy

variable {W : N.Scan} {q : Pages I E K d}

def FramedLabelRead.proposal {p : Σ v, I v} (l : FramedLabelRead π ρ a W f q p) : Page.Proposal (Σ v, I v) E K d :=
  ⟨decide ((q p).copy ≠ l.copy),p,N.σ p,Page.whole l.copy⟩

theorem FramedLabelRead.proposal_enabled {p : Σ v, I v} (l : FramedLabelRead π ρ a W f q p) :
    l.proposal.enabled = true ↔ W.More f p := by
  simp only [proposal,decide_eq_true_eq]
  exact l.enabled.symm

structure FramedCutRead (H : Physical S) (ha : N.Observes f n Z A R) (h : W.selection.Scanned A R)
    (π : Place Ω) (ρ : K →+* Ω) (a : (Σ v, I v) → ChartFrame D E Ω)
    (L : W.Ledger A R f) (T : Layout N b d) (address : Query I b d) where
  proposal : Page.Proposal (Σ v, I v) E K d
  incidence : proposal.atEnd = address.1
  partner : proposal.opposite = N.σ address.1
  enabled : proposal.enabled = true ↔ Active L T address
  output : ∀ (j : (W.slot address.1).U.L.I) (m : Finset (Fin b × Fin d)),
    address.2 = some (T.label W (p := address.1) j,m) →
    ∀ ht M, (L address.1.1 address.1.2 j (T.mask W address.1.1 m) ht).NewSlot H ha h M →
      FramedDepicts π ρ (a address.1) M proposal.output

variable (order : Oracle.Index (fun _ : Unit => Σ v, I v))
  (port : ∀ v, I v ↪ Fin b) (width : ∀ _ : Σ v, I v, Fintype.card D ≤ d)

def framedLabelProposals (l : ∀ p, FramedLabelRead π ρ a W f q p) : List (Page.Proposal (Σ v, I v) E K d) :=
  (Page.labelAddresses order b d ()).map (fun t => (l t.1).proposal)

variable (H : Physical S) (checked : W.selection.Scanned A R) (ha : N.Observes f n Z A R) in
def framedCutProposals {L : W.Ledger A R f}
    (c : ∀ t, FramedCutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t) :
    List (Page.Proposal (Σ v, I v) E K d) :=
  (Page.cutAddresses order b d ()).map (fun t => (c t).proposal)


variable {H : Physical S} {ha : N.Observes f n Z A R} {U : N.Scan}
private theorem find_labels (l : ∀ p, FramedLabelRead π ρ a W f q p) :
    (framedLabelProposals (b := b) order l).find? Page.Proposal.enabled =
      ((Page.labelAddresses order b d ()).find? (fun t => decide (W.More f t.1))).map
        (fun t => (l t.1).proposal) := by
  rw [framedLabelProposals,List.find?_map]
  apply congrArg (fun g =>
    ((Page.labelAddresses order b d ()).find? g).map (fun t => (l t.1).proposal))
  funext t
  exact Bool.eq_iff_iff.mpr ((l t.1).proposal_enabled.trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem find_cuts {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (c : ∀ t, FramedCutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t) :
    (framedCutProposals order port width H checked ha c).find? Page.Proposal.enabled =
      ((Page.cutAddresses order b d ()).find? (fun t =>
        decide (Active L (numberedLayout (N := N) order port width) t))).map
          (fun t => (c t).proposal) := by
  rw [framedCutProposals,List.find?_map]
  apply congrArg (fun g =>
    ((Page.cutAddresses order b d ()).find? g).map (fun t => (c t).proposal))
  funext t
  exact Bool.eq_iff_iff.mpr ((c t).enabled.trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem label_none (l : ∀ p, FramedLabelRead π ρ a W f q p) (emptyLabels : ∀ p, ¬ W.More f p) :
    (framedLabelProposals (b := b) order l).find? Page.Proposal.enabled = none := by
  apply List.find?_eq_none.mpr
  intro p hp enabled
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact emptyLabels t.1 ((l t.1).proposal_enabled.mp enabled)

theorem replay_framed_label (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (l : ∀ p, FramedLabelRead π ρ a W f q p) (c : List (Page.Proposal (Σ v, I v) E K d))
    (step : LabelStep H ha (numberedLayout (N := N) order port width) W U) :
    FramedRealizes π ρ a U (Page.priorityAdvance (J := fun _ : Unit => Σ v, I v)
      (K := fun _ => K) (x := ()) q (framedLabelProposals (b := b) order l) c) := by
  obtain ⟨p,first,lr,move⟩ := step
  have h : First (Page.queryPriority order ()) (fun t : Query I b d => W.More f t.1) (p,none) := by
    refine ⟨first.1,?_⟩
    rintro ⟨r,_|k⟩ hr
    · exact first.2 r hr
    · exact (Page.queryPriority_earlier order () p r k).le
  have found := find_first (Page.label_addresses_pairwise (b := b) (d := d) order ())
    (Page.all_label_addresses order b d () p) h
  rw [Page.priorityAdvance,find_labels,found]
  exact replay_framed_at geom move (FramedDepicts.reset H lr (ha.full p) (l p).read) paired physical

theorem replay_framed_cut {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (geom : FramedRealizes π ρ a W q) (paired : ∀ p, a (N.σ p) = (a p).dual)
    (physical : ∀ p, N.e p = Equiv.refl D) (l : ∀ p, FramedLabelRead π ρ a W f q p)
    (c : ∀ t, FramedCutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t)
    (none : ∀ p, ¬ W.More f p)
    (step : CutStep H ha checked (numberedLayout (N := N) order port width) L U) :
    FramedRealizes π ρ a U (Page.priorityAdvance (J := fun _ : Unit => Σ v, I v)
      (K := fun _ => K) (x := ()) q (framedLabelProposals (b := b) order l)
      (framedCutProposals order port width H checked ha c)) := by
  obtain ⟨t,first,i,m,he,ht,M,changeSlot,move⟩ := step
  have mem : t ∈ Page.cutAddresses order b d () := by
    obtain ⟨p,s⟩ := t
    cases s with
    | none => simp at he
    | some k => exact Page.all_cut_addresses order b d () p k
  have found := find_first (Page.cut_addresses_pairwise (b := b) (d := d) order ()) mem first
  simp only [Page.priorityAdvance,label_none order l none,Option.elim_none,Page.advance,
    find_cuts,found,Option.map_some,Option.elim_some,(c t).incidence,(c t).partner]
  exact replay_framed_at geom move ((c t).output i m he ht M changeSlot) paired physical

theorem replay_framed_idle {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (l : ∀ p, FramedLabelRead π ρ a W f q p)
    (c : ∀ t, FramedCutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t)
    (noLabel : ∀ p, ¬ W.More f p)
    (noCut : ∀ t, ¬ Active L (numberedLayout (N := N) order port width) t) :
    Page.priorityAdvance (J := fun _ : Unit => Σ v, I v) (K := fun _ => K) (x := ()) q
      (framedLabelProposals (b := b) order l) (framedCutProposals order port width H checked ha c) = q := by
  have hc : (framedCutProposals order port width H checked ha c).find? Page.Proposal.enabled = none := by
    apply List.find?_eq_none.mpr
    intro p hp enabled
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact noCut t ((c t).enabled.mp enabled)
  rw [Page.priorityAdvance,label_none order l noLabel,Option.elim_none,Page.advance,hc,Option.elim_none]

variable (labels cuts : Batch I E K d)

structure FramedReads where
  label : ∀ (W : N.Scan) (q : Pages I E K d), W.selection.Scanned A R →
    FramedRealizes π ρ a W q →
    ∃ l : ∀ p, FramedLabelRead π ρ a W f q p, labels q = framedLabelProposals (b := b) order l
  cut : ∀ (W : N.Scan) (q : Pages I E K d) (checked : W.selection.Scanned A R),
    FramedRealizes π ρ a W q → (labels q).find? Page.Proposal.enabled = none →
    ∀ L : W.Ledger A R f, ∃ c : ∀ t, FramedCutRead H ha checked π ρ a L
      (numberedLayout (N := N) order port width) t,
      cuts q = framedCutProposals order port width H checked ha c

variable (reads : FramedReads (H := H) (ha := ha) (a := a) (π := π) (ρ := ρ)
  order port width labels cuts)

include reads in
theorem FramedReads.step (checked : W.selection.Scanned A R)
    (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (step : Step H ha (numberedLayout (N := N) order port width) W U) :
    FramedRealizes π ρ a U (givenAdvance labels cuts q) := by
  obtain ⟨l,hl⟩ := reads.label W q checked geom
  unfold givenAdvance
  rcases step with labelStep | ⟨noLabel,_,h,L,cutStep⟩
  · rw [hl]
    exact replay_framed_label order port width geom paired physical l (cuts q) labelStep
  · obtain ⟨c,hc⟩ := reads.cut W q h geom
      ((congrArg (List.find? Page.Proposal.enabled) hl).trans (label_none order l noLabel)) L
    rw [hl,hc]
    exact replay_framed_cut order port width geom paired physical l c noLabel cutStep

include reads in
theorem FramedReads.idle (checked : W.selection.Scanned A R)
    (geom : FramedRealizes π ρ a W q)
    (idle : W.Idle A R (numberedLayout (N := N) order port width) f) :
    givenAdvance labels cuts q = q := by
  obtain ⟨noLabel,_,L,noCut⟩ := idle
  obtain ⟨l,hl⟩ := reads.label W q checked geom
  obtain ⟨c,hc⟩ := reads.cut W q checked geom
    ((congrArg (List.find? Page.Proposal.enabled) hl).trans (label_none order l noLabel)) L
  unfold givenAdvance
  rw [hl,hc]
  exact replay_framed_idle order port width l c noLabel noCut

include reads in
theorem FramedReads.chain {k : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k)
    (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    U.selection.Scanned A R ∧ FramedRealizes π ρ a U ((givenAdvance labels cuts)^[k] q) := by
  induction path with
  | start h => exact ⟨h,geom⟩
  | next _ step h ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨h,FramedReads.step order port width labels cuts reads ih.1 ih.2 paired physical step⟩

include reads in
theorem FramedReads.prefix {k j : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k) (bound : j ≤ k)
    (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    ∃ V : N.Scan, V.selection.Scanned A R ∧ FramedRealizes π ρ a V
      ((givenAdvance labels cuts)^[j] q) := by
  obtain ⟨V,path⟩ : ∃ V : N.Scan, Chain H ha (numberedLayout (N := N) order port width) W V j := by
    induction path with
    | start h =>
      cases Nat.eq_zero_of_le_zero bound
      exact ⟨W,.start h⟩
    | next g step h ih =>
      rename_i Y V k
      by_cases before : j ≤ k
      · exact ih before
      have same : j = k+1 := by omega
      exact ⟨V,same ▸ .next g step h⟩
  exact ⟨V,FramedReads.chain order port width labels cuts reads path geom paired physical⟩

include reads in
theorem FramedReads.padded {k j : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k) (bound : k ≤ j)
    (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (idle : U.Idle A R (numberedLayout (N := N) order port width) f) :
    FramedRealizes π ρ a U ((givenAdvance labels cuts)^[j] q) := by
  let advance := givenAdvance labels cuts
  obtain ⟨checked,finish⟩ := FramedReads.chain order port width labels cuts reads path geom paired physical
  have fixed : advance (advance^[k] q) = advance^[k] q :=
    FramedReads.idle order port width labels cuts reads checked finish idle
  have pad (m : ℕ) : advance^[m] (advance^[k] q) = advance^[k] q := by
    induction m with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le bound
  have eq : advance^[k+m] q = advance^[k] q := by
    rw [Nat.add_comm,Function.iterate_add_apply,pad]
  exact eq ▸ finish

include reads in
theorem FramedReads.capacity {k : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k)
    (geom : FramedRealizes π ρ a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (idle : U.Idle A R (numberedLayout (N := N) order port width) f) (j : ℕ)
    (p : Σ v,I v) : ((givenAdvance labels cuts)^[j] q p).count ≤ d := by
  by_cases within : j ≤ k
  · obtain ⟨T,_,realizes⟩ := FramedReads.prefix order port width labels cuts reads path within geom paired physical
    exact (realizes p).count.le.trans ((T.slot p).U.capacity.trans (width p))
  · have after := FramedReads.padded order port width labels cuts reads path
      (Nat.le_of_lt (Nat.lt_of_not_ge within)) geom paired physical idle
    exact (after p).count.le.trans ((U.slot p).U.capacity.trans (width p))

end Holant.Pauli.Sites.Scan
