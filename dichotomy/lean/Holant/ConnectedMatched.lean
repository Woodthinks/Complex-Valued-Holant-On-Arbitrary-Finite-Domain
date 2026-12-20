import Holant.ConnectedCut
import Holant.ConnectedTransfer
import Holant.ConnectedShape
import Holant.MatchedCovers
import Holant.ManyWireRankCriterion

/-! Testing connected bases suffices. A rank-drop witness uses two
copies of just one physical wire. Under a disconnected cut, all the
wiring on the other side contributes a scalar. Hence the witness
belongs to the same output cone on a strictly smaller base. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Pauli

variable {C A B D : Type} [Fintype C] [DecidableEq C]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem cut_allows_left (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D)
    (i : A × Bool) {M : Channel.Op (D × D)}
    (h : let P := spot D (e.symm (.inl i.1),i.2)
         (P.pair P).Allows (start (cutTensor e U V)) M) :
    ((spot D i).pair (spot D i)).Allows (start U) M :=
  allows_of_shapes (fun hh => cut_shape_left e U V i hh) h

theorem physical_cut (e : C ≃ A ⊕ B) {U : Op A D} {V : Op B D}
    (hb : Balanced (cutTensor e U V)) (hU : Physical (start U)) (hV : Physical (start V)) :
    Physical (start (cutTensor e U V)) := by
  apply physical_of_wireRankStable (start_one _) (fun _ => ⟨()⟩) (balanced_start hb)
  rintro ⟨c,s⟩ M N ht hn hav hl hr
  obtain ⟨a|b,rfl⟩ := e.symm.surjective c
  · exact wireRankStable_of_physical hU (a,s) ht hn
      (hav.mono (fun _ h => cut_allows_left e U V (a,s) h)) hl hr
  · rw [cutTensor_swap] at hav
    exact wireRankStable_of_physical hV (b,s) ht hn
      (hav.mono (fun _ h => cut_allows_left (e.trans (Equiv.sumComm A B)) V U (b,s) h)) hl hr

/-- The connected-base criterion ignores the null orbit. A base must
have an edge, so it always has a vertex. -/
def ConnectedMatched (F : Alphabet D) : Prop :=
  ∀ (G : Instance F), Connected G → 0 < G.edges →
    ∀ R : Representative G, R.val ≠ 0 → R.Matched

theorem matched_up_to (bound : ℕ)
    (h : ∀ G : Instance F, G.vertices ≤ bound → Connected G → 0 < G.edges →
      ∀ R : Representative G, R.val ≠ 0 → R.Matched)
    (G : Instance F) (hg : G.vertices ≤ bound) :
    ∀ T : Representative G, T.val ≠ 0 → T.Matched := by
  have step (n : ℕ) : ∀ (G : Instance F), G.vertices = n → G.vertices ≤ bound →
      ∀ T : Representative G, T.val ≠ 0 → T.Matched := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G he le T ht
      by_cases hg : 0 < G.edges
      · have hv : 0 < G.vertices := Fin.pos ((ends G).symm (⟨0,hg⟩,false)).1
        by_cases hc : Connected G
        · exact h G le hc hg T ht
        obtain ⟨H,K,hH,hK,e,eq⟩ := split_disconnected G hv hc
        obtain ⟨R,S,hr,hs,hval⟩ := T.cut ht e eq
        have p := R.matched_iff.mp (ih _ (hH.trans_eq he) H rfl (hH.le.trans le) R hr)
        have q := S.matched_iff.mp (ih _ (hK.trans_eq he) K rfl (hK.le.trans le) S hs)
        have hb := T.balanced
        apply T.matched_iff.mpr
        rw [hval] at hb ⊢
        exact physical_cut e hb p q
      · apply T.matched_iff.mpr
        apply physical_of_wireRankStable (start_one _) (fun _ => ⟨()⟩) (balanced_start T.balanced)
        intro i
        exact (hg (Fin.pos i.1)).elim
  exact step G.vertices G rfl hg

theorem matched_on_covers_of_connected (h : ConnectedMatched F) : MatchedOnCovers F :=
  fun G => matched_up_to G.vertices (fun X _ => h X) G le_rfl

theorem connected_iff_matched : ConnectedMatched F ↔ MatchedOnCovers F :=
  ⟨matched_on_covers_of_connected, fun h G _ _ => h G⟩

theorem hard_on_connected_failure (h : ¬ ConnectedMatched F) :
    Difficult F ∧ ∃ G : Instance F, Connected G ∧ 0 < G.edges ∧ CoverHard G ∧
      ∃ R : Representative G, R.val ≠ 0 ∧ ¬ R.Matched := by
  unfold ConnectedMatched at h
  push Not at h
  obtain ⟨G,hc,hg,R,hr,hf⟩ := h
  have hard := R.hard_on_failure hf
  exact ⟨hard.hard,G,hc,hg,hard,R,hr,hf⟩

end Holant.Many
