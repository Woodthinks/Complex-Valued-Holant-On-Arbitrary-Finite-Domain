import Holant.MachineScanTerminal

/-! Every numerical round follows the supplied geometric scan step. The
certificate for a cut uses the ledger of that step, so a choice of local
block frames in the geometric construction does not change the argument. -/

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
  {π : Place Ω} {ρ : K →+* Ω} {a : (Σ v, I v) → BasisMap D E Ω} {b d : ℕ}
  {H : Physical S} {ha : N.Observes f n Z A R} {W U : N.Scan} {q : Pages I E K d}
  (order : Oracle.Index (fun _ : Unit => Σ v, I v))
  (port : ∀ v, I v ↪ Fin b) (width : ∀ _ : Σ v, I v, Fintype.card D ≤ d)

private theorem find_labels (l : ∀ p, LabelRead π ρ a W f q p) :
    (labelProposals (b := b) order l).find? Page.Proposal.enabled =
      ((Page.labelAddresses order b d ()).find? (fun t => decide (W.More f t.1))).map
        (fun t => (l t.1).proposal) := by
  rw [labelProposals,List.find?_map]
  apply congrArg (fun g =>
    ((Page.labelAddresses order b d ()).find? g).map (fun t => (l t.1).proposal))
  funext t
  exact Bool.eq_iff_iff.mpr ((l t.1).proposal_enabled.trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem find_cuts {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (c : ∀ t, CutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t) :
    (cutProposals H checked ha order port width c).find? Page.Proposal.enabled =
      ((Page.cutAddresses order b d ()).find? (fun t =>
        decide (Active L (numberedLayout (N := N) order port width) t))).map
          (fun t => (c t).proposal) := by
  rw [cutProposals,List.find?_map]
  apply congrArg (fun g =>
    ((Page.cutAddresses order b d ()).find? g).map (fun t => (c t).proposal))
  funext t
  exact Bool.eq_iff_iff.mpr ((c t).enabled.trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem label_none (l : ∀ p, LabelRead π ρ a W f q p) (emptyLabels : ∀ p, ¬ W.More f p) :
    (labelProposals (b := b) order l).find? Page.Proposal.enabled = none := by
  apply List.find?_eq_none.mpr
  intro p hp enabled
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact emptyLabels t.1 ((l t.1).proposal_enabled.mp enabled)

theorem replay_label_given (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (l : ∀ p, LabelRead π ρ a W f q p) (c : List (Page.Proposal (Σ v, I v) E K d))
    (step : LabelStep H ha (numberedLayout (N := N) order port width) W U) :
    Realizes (π := π) (ρ := ρ) a U (Page.priorityAdvance (J := fun _ : Unit => Σ v, I v)
      (K := fun _ => K) (x := ()) q (labelProposals (b := b) order l) c) := by
  obtain ⟨p,first,lr,move⟩ := step
  have h : First (Page.queryPriority order ()) (fun t : Query I b d => W.More f t.1) (p,none) := by
    refine ⟨first.1,?_⟩
    rintro ⟨r,_|k⟩ hr
    · exact first.2 r hr
    · exact (Page.queryPriority_earlier order () p r k).le
  have found := find_first (Page.label_addresses_pairwise (b := b) (d := d) order ())
    (Page.all_label_addresses order b d () p) h
  rw [Page.priorityAdvance,find_labels,found]
  exact replay_at geom move (Depicts.reset H lr (ha.full p) (l p).read) paired physical

theorem replay_cut_given {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (geom : Realizes (π := π) (ρ := ρ) a W q) (paired : ∀ p, a (N.σ p) = (a p).dual)
    (physical : ∀ p, N.e p = Equiv.refl D) (l : ∀ p, LabelRead π ρ a W f q p)
    (c : ∀ t, CutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t)
    (none : ∀ p, ¬ W.More f p)
    (step : CutStep H ha checked (numberedLayout (N := N) order port width) L U) :
    Realizes (π := π) (ρ := ρ) a U (Page.priorityAdvance (J := fun _ : Unit => Σ v, I v)
      (K := fun _ => K) (x := ()) q (labelProposals (b := b) order l)
      (cutProposals H checked ha order port width c)) := by
  obtain ⟨t,first,i,m,he,ht,M,changeSlot,move⟩ := step
  have mem : t ∈ Page.cutAddresses order b d () := by
    obtain ⟨p,s⟩ := t
    cases s with
    | none => simp at he
    | some k => exact Page.all_cut_addresses order b d () p k
  have found := find_first (Page.cut_addresses_pairwise (b := b) (d := d) order ()) mem first
  simp only [Page.priorityAdvance,label_none order l none,Option.elim_none,Page.advance,
    find_cuts,found,Option.map_some,Option.elim_some,(c t).incidence,(c t).partner]
  exact replay_at geom move ((c t).output i m he ht M changeSlot) paired physical

theorem replay_idle_given {checked : W.selection.Scanned A R} {L : W.Ledger A R f}
    (l : ∀ p, LabelRead π ρ a W f q p)
    (c : ∀ t, CutRead H ha checked π ρ a L (numberedLayout (N := N) order port width) t)
    (noLabel : ∀ p, ¬ W.More f p)
    (noCut : ∀ t, ¬ Active L (numberedLayout (N := N) order port width) t) :
    Page.priorityAdvance (J := fun _ : Unit => Σ v, I v) (K := fun _ => K) (x := ()) q
      (labelProposals (b := b) order l) (cutProposals H checked ha order port width c) = q := by
  have hc : (cutProposals H checked ha order port width c).find? Page.Proposal.enabled = none := by
    apply List.find?_eq_none.mpr
    intro p hp enabled
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact noCut t ((c t).enabled.mp enabled)
  rw [Page.priorityAdvance,label_none order l noLabel,Option.elim_none,Page.advance,hc,Option.elim_none]

variable (labels cuts : Batch I E K d)

abbrev givenAdvance (q : Pages I E K d) : Pages I E K d :=
  Page.priorityAdvance (J := fun _ : Unit => Σ v, I v) (K := fun _ => K) (x := ())
    q (labels q) (cuts q)

structure ReadsGiven where
  label : ∀ (W : N.Scan) (q : Pages I E K d), W.selection.Scanned A R →
    Realizes (π := π) (ρ := ρ) a W q →
    ∃ l : ∀ p, LabelRead π ρ a W f q p, labels q = labelProposals (b := b) order l
  cut : ∀ (W : N.Scan) (q : Pages I E K d) (checked : W.selection.Scanned A R),
    Realizes (π := π) (ρ := ρ) a W q → (labels q).find? Page.Proposal.enabled = none →
    ∀ L : W.Ledger A R f, ∃ c : ∀ t, CutRead H ha checked π ρ a L
      (numberedLayout (N := N) order port width) t,
      cuts q = cutProposals H checked ha order port width c

variable (reads : ReadsGiven (H := H) (ha := ha) (a := a) (π := π) (ρ := ρ)
  order port width labels cuts)

include reads in
theorem ReadsGiven.step (checked : W.selection.Scanned A R)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (step : Step H ha (numberedLayout (N := N) order port width) W U) :
    Realizes (π := π) (ρ := ρ) a U (givenAdvance labels cuts q) := by
  obtain ⟨l,hl⟩ := reads.label W q checked geom
  unfold givenAdvance
  rcases step with labelStep | ⟨noLabel,_,h,L,cutStep⟩
  · rw [hl]
    exact replay_label_given order port width geom paired physical l (cuts q) labelStep
  · obtain ⟨c,hc⟩ := reads.cut W q h geom
      ((congrArg (List.find? Page.Proposal.enabled) hl).trans (label_none order l noLabel)) L
    rw [hl,hc]
    exact replay_cut_given order port width geom paired physical l c noLabel cutStep

include reads in
theorem ReadsGiven.idle (checked : W.selection.Scanned A R)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (idle : W.Idle A R (numberedLayout (N := N) order port width) f) :
    givenAdvance labels cuts q = q := by
  obtain ⟨noLabel,_,L,noCut⟩ := idle
  obtain ⟨l,hl⟩ := reads.label W q checked geom
  obtain ⟨c,hc⟩ := reads.cut W q checked geom
    ((congrArg (List.find? Page.Proposal.enabled) hl).trans (label_none order l noLabel)) L
  unfold givenAdvance
  rw [hl,hc]
  exact replay_idle_given order port width l c noLabel noCut

include reads in
theorem ReadsGiven.chain {k : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    U.selection.Scanned A R ∧ Realizes (π := π) (ρ := ρ) a U ((givenAdvance labels cuts)^[k] q) := by
  induction path with
  | start h => exact ⟨h,geom⟩
  | next _ step h ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨h,ReadsGiven.step order port width labels cuts reads ih.1 ih.2 paired physical step⟩

include reads in
theorem ReadsGiven.prefix {k j : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k) (bound : j ≤ k)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    ∃ V : N.Scan, V.selection.Scanned A R ∧ Realizes (π := π) (ρ := ρ) a V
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
  exact ⟨V,ReadsGiven.chain order port width labels cuts reads path geom paired physical⟩

include reads in
theorem ReadsGiven.padded {k j : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k) (bound : k ≤ j)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (idle : U.Idle A R (numberedLayout (N := N) order port width) f) :
    Realizes (π := π) (ρ := ρ) a U ((givenAdvance labels cuts)^[j] q) := by
  let advance := givenAdvance labels cuts
  obtain ⟨checked,finish⟩ := ReadsGiven.chain order port width labels cuts reads path geom paired physical
  have fixed : advance (advance^[k] q) = advance^[k] q :=
    ReadsGiven.idle order port width labels cuts reads checked finish idle
  have pad (m : ℕ) : advance^[m] (advance^[k] q) = advance^[k] q := by
    induction m with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le bound
  have eq : advance^[k+m] q = advance^[k] q := by
    rw [Nat.add_comm,Function.iterate_add_apply,pad]
  exact eq ▸ finish

include reads in
theorem ReadsGiven.capacity {k : ℕ}
    (path : Chain H ha (numberedLayout (N := N) order port width) W U k)
    (geom : Realizes (π := π) (ρ := ρ) a W q)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)
    (idle : U.Idle A R (numberedLayout (N := N) order port width) f) (j : ℕ)
    (p : Σ v,I v) : ((givenAdvance labels cuts)^[j] q p).count ≤ d := by
  by_cases within : j ≤ k
  · obtain ⟨T,_,realizes⟩ := ReadsGiven.prefix order port width labels cuts reads path within geom paired physical
    exact realizes_capacity T _ realizes (width p) p
  · have after := ReadsGiven.padded order port width labels cuts reads path
      (Nat.le_of_lt (Nat.lt_of_not_ge within)) geom paired physical idle
    exact realizes_capacity U _ after (width p) p

end Holant.Pauli.Sites.Scan
