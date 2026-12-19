import Holant.MachineScanOrdered
import Holant.MachineScanProposalCorrect

/-! Relate a numerical priority round to a geometric strict step or a
complete scan. Probe certificates are local to the addressed current page. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open scoped Classical
open Conditional Replay Slot Change Assembly Filtration.Spectra
open Slot.Array MatchedSpace Descent

variable {α C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D} {n : ℕ} {Z : Set ℂ}
  {π : Place Ω} {ρ : K →+* Ω} {a : (Σ v, I v) → BasisMap D E Ω} {b d : ℕ}

abbrev Pages (I : V → Type) (E K : Type) (d : ℕ) := (Σ v, I v) → Page d E K

def Realizes (a : (Σ v, I v) → BasisMap D E Ω) (W : N.Scan) (q : Pages I E K d) :=
  ∀ t, Depicts π ρ (a t) (W.slot t) (q t)

variable {W : N.Scan} {q : Pages I E K d} {T : Layout N b d}
  (H : Physical S) (h : W.selection.Scanned A R) (hf : N.Prepared f n Z)
  (ha : N.Observes f n Z A R)

structure LabelRead (π : Place Ω) (ρ : K →+* Ω) (a : (Σ v, I v) → BasisMap D E Ω)
    (W : N.Scan) (f : ∀ v, Config (Local I (fun _ => D) v) → ℂ) (q : Pages I E K d) (p : Σ v, I v) where
  copy : Page.Copy E K
  read : ((a p).pair (a p)).Holds π ρ
    (Register.control (named (branchSupport (W.selection.E p.1) (f p.1) p.2))
      (named (branchSupport (W.selection.E p.1) (f p.1) p.2))) copy
  enabled : W.More f p ↔ (q p).copy ≠ copy

def LabelRead.proposal {p : Σ v, I v} (l : LabelRead π ρ a W f q p) : Page.Proposal (Σ v, I v) E K d :=
  ⟨decide ((q p).copy ≠ l.copy),p,N.σ p,Page.whole l.copy⟩

theorem LabelRead.proposal_enabled {p : Σ v, I v} (l : LabelRead π ρ a W f q p) :
    l.proposal.enabled = true ↔ W.More f p := by
  simp only [proposal,decide_eq_true_eq]
  exact l.enabled.symm

include H h hf ha in
theorem LabelRead.apply {p : Σ v, I v} (l : LabelRead π ρ a W f q p) (active : W.More f p) :
    ∃ (U : N.Scan), U.selection.Scanned A R ∧
      ∃ lr : RegisterAt A (R p) S (N.position p) (N.active p)
        (named (branchSupport (W.selection.E p.1) (f p.1) p.2)),
      W.Replaces U p (Numbered.atomic H (R := R) lr (ha.full p)) ∧
      Depicts π ρ (a p) (Numbered.atomic H (R := R) lr (ha.full p)) l.proposal.output := by
  let lr := (h.labels H hf ha p.1 p.2).1
  let k := Numbered.atomic H (R := R) lr (ha.full p)
  obtain ⟨U,hu,move⟩ := update ha h k (Profile.atomic_screened H (R := R) lr (ha.full p))
    (Profile.cost_lt (.inl active))
  exact ⟨U,hu,lr,move,Depicts.reset H lr (ha.full p) l.read⟩

structure CutRead (H : Physical S) (ha : N.Observes f n Z A R) (h : W.selection.Scanned A R)
    (π : Place Ω) (ρ : K →+* Ω) (a : (Σ v, I v) → BasisMap D E Ω)
    (L : W.Ledger A R f) (T : Layout N b d) (address : Query I b d) where
  proposal : Page.Proposal (Σ v, I v) E K d
  incidence : proposal.atEnd = address.1
  partner : proposal.opposite = N.σ address.1
  enabled : proposal.enabled = true ↔ Active L T address
  output : ∀ (j : (W.slot address.1).U.L.I) (m : Finset (Fin b × Fin d)),
    address.2 = some (T.label W (p := address.1) j,m) →
    ∀ ht M, (L address.1.1 address.1.2 j (T.mask W address.1.1 m) ht).NewSlot H ha h M →
      Depicts π ρ (a address.1) M proposal.output

variable (order : Oracle.Index (fun _ : Unit => Σ v, I v))
  (port : ∀ v, I v ↪ Fin b) (width : ∀ _ : Σ v, I v, Fintype.card D ≤ d)

abbrev numberedLayout : Layout N b d := Layout.ofOrdinals (x := ()) order (Equiv.refl _) port width

def labelProposals (l : ∀ p, LabelRead π ρ a W f q p) : List (Page.Proposal (Σ v, I v) E K d) :=
  (Page.labelAddresses order b d ()).map (fun t => (l t.1).proposal)

def cutProposals {L : W.Ledger A R f}
    (c : ∀ t, CutRead H ha h π ρ a L (numberedLayout (N := N) order port width) t) :
    List (Page.Proposal (Σ v, I v) E K d) :=
  (Page.cutAddresses order b d ()).map (fun t => (c t).proposal)

theorem label_find_none (l : ∀ p, LabelRead π ρ a W f q p)
    (none : (labelProposals (b := b) order l).find? Page.Proposal.enabled = none) :
    ∀ p, ¬ W.More f p := by
  intro p more
  have mem : (l p).proposal ∈ labelProposals (b := b) order l :=
    List.mem_map.mpr ⟨(p,Option.none),Page.all_label_addresses order b d () p,rfl⟩
  exact List.find?_eq_none.mp none _ mem ((l p).proposal_enabled.mpr more)

variable (geom : Realizes (π := π) (ρ := ρ) a W q)
  (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D)

include H h hf ha geom paired physical in
theorem priority_label (l : ∀ p, LabelRead π ρ a W f q p)
    (c : List (Page.Proposal (Σ v, I v) E K d))
    (someLabel : (labelProposals (b := b) order l).find? Page.Proposal.enabled ≠ none) :
    ∃ U : N.Scan, U.selection.Scanned A R ∧ Step H ha (numberedLayout (N := N) order port width) W U ∧
      Realizes (π := π) (ρ := ρ) a U (Page.priorityAdvance (J := fun _ : Unit => Σ v, I v)
        (K := fun _ => K) (x := ()) q (labelProposals (b := b) order l) c) := by
  let labels := Page.labelAddresses order b d ()
  let test (t : Query I b d) := decide (W.More f t.1)
  have test_eq : (fun t : Query I b d => (l t.1).proposal.enabled) = test := by
    funext t
    exact Bool.eq_iff_iff.mpr ((l t.1).proposal_enabled.trans (Iff.of_eq decide_eq_true_eq).symm)
  have find : (labelProposals (b := b) order l).find? Page.Proposal.enabled =
      (labels.find? test).map (fun t => (l t.1).proposal) := by
    rw [labelProposals,List.find?_map]
    exact congrArg (fun g => (labels.find? g).map (fun t => (l t.1).proposal)) test_eq
  cases qh : labels.find? test with
  | none => exact (someLabel (find.trans (congrArg (Option.map _) qh))).elim
  | some t =>
    obtain ⟨p,_,he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some qh)
    subst t
    have first := first_label_of_find (N := N) (port := port) (size := width) order (Equiv.refl _)
      (test := W.More f) qh
    obtain ⟨U,hu,lr,move,new⟩ := (l p).apply H h hf ha first.1
    refine ⟨U,hu,.inl ⟨p,first,lr,move⟩,?_⟩
    rw [Page.priorityAdvance,find,qh]
    exact replay_at geom move new paired physical

include H h hf ha geom paired physical in
theorem priority_cut (l : ∀ p, LabelRead π ρ a W f q p) (L : W.Ledger A R f)
    (c : ∀ t, CutRead H ha h π ρ a L (numberedLayout (N := N) order port width) t)
    (noLabel : (labelProposals (b := b) order l).find? Page.Proposal.enabled = none) :
    let next := Page.priorityAdvance (J := fun _ : Unit => Σ v, I v) (K := fun _ => K) (x := ()) q
      (labelProposals (b := b) order l) (cutProposals H h ha order port width c)
    (W.Idle A R (numberedLayout (N := N) order port width) f ∧ next = q) ∨
      ∃ U : N.Scan, U.selection.Scanned A R ∧ Step H ha (numberedLayout (N := N) order port width) W U ∧
        Realizes (π := π) (ρ := ρ) a U next := by
  let T := numberedLayout (N := N) order port width
  let test (t : Query I b d) := decide (Active L T t)
  let queries := Page.cutAddresses order b d ()
  have test_eq : (fun t : Query I b d => (c t).proposal.enabled) = test := by
    funext t
    exact Bool.eq_iff_iff.mpr ((c t).enabled.trans (Iff.of_eq decide_eq_true_eq).symm)
  have find : (cutProposals H h ha order port width c).find? Page.Proposal.enabled =
      (queries.find? test).map (fun t => (c t).proposal) := by
    rw [cutProposals,List.find?_map]
    exact congrArg (fun g => (queries.find? g).map (fun t => (c t).proposal)) test_eq
  have none := label_find_none order l noLabel
  have full : W.selection.FullAt f := fun v t => (h.labels H hf ha v t).2.resolve_left (none ⟨v,t⟩)
  have invalid (t : Σ v, I v) : ¬ Active L T (t,Option.none) := by
    rintro ⟨_,_,he,_⟩
    simp at he
  cases found : queries.find? test with
  | none =>
    refine .inl ⟨⟨none,full,L,?_⟩,?_⟩
    · rintro ⟨t,_|z⟩ active
      · exact invalid t active
      exact List.find?_eq_none.mp found (t,some z) (Page.all_cut_addresses order b d () t z)
        (decide_eq_true active)
    · simp [Page.priorityAdvance,noLabel,Page.advance,find,found]
  | some t =>
    obtain ⟨p,_|k⟩ := t
    · have active : test (p,Option.none) = true := List.find?_some found
      exact (invalid p (of_decide_eq_true active)).elim
    have first := first_cut_of_find (N := N) (port := port) (size := width) order (Equiv.refl _)
      (test := Active L T) invalid found
    obtain ⟨i,m,he,ht,strict⟩ := first.1
    obtain ⟨M,U,hu,changeSlot,move⟩ := Entry.advance H ha h _ strict
    refine .inr ⟨U,hu,.inr ⟨none,full,h,L,⟨p,some k⟩,first,i,m,he,ht,M,changeSlot,move⟩,?_⟩
    simp only [Page.priorityAdvance,noLabel,Option.elim_none,Page.advance,find,found,Option.map_some,
      Option.elim_some,(c (p,some k)).incidence,(c (p,some k)).partner]
    exact replay_at geom move ((c (p,some k)).output i m he ht M changeSlot) paired physical

end Holant.Pauli.Sites.Scan
