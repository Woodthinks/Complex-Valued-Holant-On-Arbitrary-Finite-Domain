import Holant.RankRule
import Holant.ChannelSelector

/-! Supplying the equality projection and all of the selected returns
in the same network. Each extra step uses the preceding joint source. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank.Source
open Holant.Channel.Register
variable {D : Type} [Fintype D] [DecidableEq D]
variable {R : Submonoid (Mat D)} {E : Set (Mat D) → Prop} {P U : Mat D}

theorem restrict (s : Source E R) {T : Submonoid (Mat D)} (e : T ≤ R) :
    Source E T := ⟨s.rule,s.rule.restrict s.eval e,s.field.mono e⟩

theorem selector (s : Source E R) (h : Selectable R P) (ha : Alg P) :
    Source E (enlarge R P) := by
  obtain ⟨A,hA,hs,B,hB,ht⟩ := h.steps
  have s₁ := s.adjoin hA hs (s.alg_sandwich hA ha)
  apply (s₁.adjoin hB ht ha).restrict
  apply Submonoid.closure_le.mpr
  rintro U (rfl|hu)
  · exact mem_enlarge _ _
  · exact le_enlarge _ _ (le_enlarge _ _ hu)

theorem admitted (s : Source E R) (h : Admitted R P U) (ha : Alg P) (hb : Alg U) :
    Source E (enlarge (enlarge R P) U) := by
  obtain ⟨hp,l,r,t,m⟩ := h
  exact (s.selector hp ha).supported hp.1 (mem_enlarge _ _) l r t (seen_mono (le_enlarge _ _) m) hb

theorem simultaneously (s : Source E R) (h : Admitted R P U) (ha : Alg P) (hb : Alg U) :
    E (insert U (insert P (Carr R))) := by
  apply s.rule.restrict (s.admitted h ha hb).eval
  exact Set.insert_subset (mem_enlarge _ _) (fun _ hx => le_enlarge _ _
    ((Set.insert_subset (mem_enlarge _ _) (le_enlarge R P : Carr R ⊆ Carr (enlarge R P))) hx))

end Holant.Rank.Source
