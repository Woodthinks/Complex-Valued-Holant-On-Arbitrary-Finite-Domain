import Holant.MachineScanExactRound

/-! The bounded numerical run reaches a complete geometric scan. Once the
pages represent an idle scan, every remaining scheduled round leaves them
unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Channel Cook.Directed Oracle.Chart.Transfer
open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D} {n : ℕ} {Z : Set ℂ}
  {π : Descent.Place Ω} {ρ : K →+* Ω} {a : (Σ v, I v) → BasisMap D E Ω} {b d : ℕ}
  {H : Physical S} {ha : N.Observes f n Z A R} {T : Layout N b d}

theorem iterate_complete (advance : Pages I E K d → Pages I E K d)
    (round : ∀ W q, W.selection.Scanned A R → Realizes (π := π) (ρ := ρ) a W q →
      (W.Idle A R T f ∧ advance q = q) ∨ ∃ U : N.Scan, U.selection.Scanned A R ∧ Step H ha T W U ∧
        Realizes (π := π) (ρ := ρ) a U (advance q))
    (k : ℕ) (W : N.Scan) (q : Pages I E K d) (scanned : W.selection.Scanned A R)
    (depict : Realizes (π := π) (ρ := ρ) a W q) (budget : W.selection.cost ≤ k) :
    ∃ U : N.Scan, U.selection.Scanned A R ∧ U.Idle A R T f ∧ U.selection.CompleteAt f ∧
      Realizes (π := π) (ρ := ρ) a U (advance^[k] q) := by
  have stable (q : Pages I E K d) (fixed : advance q = q) (m : ℕ) : advance^[m] q = q := by
    induction m with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,fixed]
  induction k generalizing W q with
  | zero =>
    rcases round W q scanned depict with ⟨idle,_⟩ | ⟨U,_,drop,_⟩
    · obtain ⟨L,nocut⟩ := idle.2.2
      exact ⟨W,scanned,idle,complete_of_idle idle.2.1 L T nocut,depict⟩
    · exact (Nat.not_lt_zero _ (drop.decrease.trans_le budget)).elim
  | succ j ih =>
    rcases round W q scanned depict with ⟨idle,fixed⟩ | ⟨U,scanned',drop,depict'⟩
    · rw [stable q fixed (j+1)]
      obtain ⟨L,nocut⟩ := idle.2.2
      exact ⟨W,scanned,idle,complete_of_idle idle.2.1 L T nocut,depict⟩
    · rw [Function.iterate_succ_apply]
      exact ih U (advance q) scanned' depict' (Nat.le_of_lt_succ (drop.decrease.trans_le budget))

theorem iterate_realizes (advance : Pages I E K d → Pages I E K d)
    (round : ∀ W q, W.selection.Scanned A R → Realizes (π := π) (ρ := ρ) a W q →
      (W.Idle A R T f ∧ advance q = q) ∨ ∃ U : N.Scan, U.selection.Scanned A R ∧ Step H ha T W U ∧
        Realizes (π := π) (ρ := ρ) a U (advance q))
    (k : ℕ) (W : N.Scan) (q : Pages I E K d) (scanned : W.selection.Scanned A R)
    (depict : Realizes (π := π) (ρ := ρ) a W q) :
    ∃ U : N.Scan, U.selection.Scanned A R ∧ Realizes (π := π) (ρ := ρ) a U (advance^[k] q) := by
  induction k with
  | zero => exact ⟨W,scanned,depict⟩
  | succ m ih =>
    obtain ⟨U,hU,depictU⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases round U (advance^[m] q) hU depictU with ⟨_,fixed⟩ | ⟨V,hV,_,depictV⟩
    · rw [fixed]
      exact ⟨U,hU,depictU⟩
    · exact ⟨V,hV,depictV⟩

theorem realizes_capacity (W : N.Scan) (q : Pages I E K d)
    (depict : Realizes (π := π) (ρ := ρ) a W q) (width : Fintype.card D ≤ d) : ∀ i, (q i).count ≤ d :=
  fun i => (depict i).count.le.trans ((W.slot i).U.capacity.trans width)

variable (order : Oracle.Index (fun _ : Unit => Σ v, I v))
  (port : ∀ v, I v ↪ Fin b) (width : ∀ _ : Σ v, I v, Fintype.card D ≤ d)

abbrev Batch (I : V → Type) (E K : Type) (d : ℕ) := Pages I E K d → List (Page.Proposal (Σ v, I v) E K d)

/-- Every round is correct when the scheduled proposal lists report the
local arithmetic observations on the pages they were given. -/
theorem priority_replays (hf : N.Prepared f n Z) (labels cuts : Batch I E K d)
    (labelRead : ∀ (W : N.Scan) (q : Pages I E K d), W.selection.Scanned A R → Realizes (π := π) (ρ := ρ) a W q →
      ∃ l : ∀ p, LabelRead π ρ a W f q p, labels q = labelProposals (b := b) order l)
    (cutRead : ∀ (W : N.Scan) (q : Pages I E K d) (h : W.selection.Scanned A R), Realizes (π := π) (ρ := ρ) a W q →
      (labels q).find? Page.Proposal.enabled = none → ∃ (L : W.Ledger A R f)
        (c : ∀ t, CutRead H ha h π ρ a L (numberedLayout (N := N) order port width) t),
      cuts q = cutProposals H h ha order port width c)
    (paired : ∀ p, a (N.σ p) = (a p).dual) (physical : ∀ p, N.e p = Equiv.refl D) :
    ∀ (W : N.Scan) (q : Pages I E K d), W.selection.Scanned A R → Realizes (π := π) (ρ := ρ) a W q →
      let next := Page.priorityAdvance (J := fun _ : Unit => Σ v, I v) (K := fun _ => K) (x := ()) q
        (labels q) (cuts q)
      (W.Idle A R (numberedLayout (N := N) order port width) f ∧ next = q) ∨
      ∃ U : N.Scan, U.selection.Scanned A R ∧ Step H ha (numberedLayout (N := N) order port width) W U ∧
        Realizes (π := π) (ρ := ρ) a U next := by
  intro W q h depict
  obtain ⟨l,hl⟩ := labelRead W q h depict
  by_cases none : (labels q).find? Page.Proposal.enabled = none
  · obtain ⟨L,c,hc⟩ := cutRead W q h depict none
    rw [hl,hc]
    exact priority_cut H h hf ha order port width depict paired physical l L c (hl ▸ none)
  · rw [hl]
    exact .inr (priority_label H h hf ha order port width depict paired physical l (cuts q) (hl ▸ none))

end Holant.Pauli.Sites.Scan
