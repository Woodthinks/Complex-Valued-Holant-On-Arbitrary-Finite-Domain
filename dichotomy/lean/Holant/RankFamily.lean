import Holant.RankTransform

/-! Pulling an evaluator back along a finite family of representations.
The witnesses share one physical monoid, so subsequent operations may
freely mix the transported gates in the same diagram. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Channel.Register
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : Set (Mat Y) → Prop} {T : Submonoid (Mat Y)} {R : Submonoid (Mat X)}
    {A B : Mat X} {f : I → Mat X → Mat Y}

def Transport (L : Submonoid (Mat Y)) (f : I → Mat X → Mat Y) (E : Set (Mat Y) → Prop) (S : Set (Mat X)) : Prop :=
  ∃ T : Submonoid (Mat Y), L ≤ T ∧ Source E T ∧ ∀ i, ∀ M ∈ S, f i M ∈ T

theorem lift_family (h : ∀ i, Transform (f i)) (s : Source E T)
    (e : ∀ i, ∀ M ∈ R, f i M ∈ T)
    (ha : A ∈ R) (hs : Step (Carr R) A B) (hb : Alg B) (J : Finset I) :
    ∃ L : Submonoid (Mat Y), T ≤ L ∧ Source E L ∧ ∀ i ∈ J, ∀ M ∈ enlarge R B, f i M ∈ L := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨T,le_rfl,s,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨L,hL,sL,r⟩ := ih
    obtain ⟨s',hr⟩ := (h i).extend ha (fun M hm => hL (e i M hm)) hs hb sL
    refine ⟨_,hL.trans (le_enlarge _ _),s',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr
    · exact fun M hm => le_enlarge _ _ (r j hj M hm)

theorem transport_rule {L₀ : Submonoid (Mat Y)} [Fintype I] (h : ∀ i, Transform (f i)) :
    Rule (Transport L₀ f E) := by
  constructor
  · rintro S V ⟨L,l,s,m⟩ e
    exact ⟨L,l,s,fun i x hx => m i x (e hx)⟩
  · rintro R A B ⟨L,l,s,e⟩ _ ha hs hb
    obtain ⟨U,lu,t,hU⟩ := lift_family h s e ha hs hb Finset.univ
    exact ⟨U,l.trans lu,t,fun i => hU i (Finset.mem_univ i)⟩

def Inside (T : Submonoid (Mat Y)) (E : Set (Mat Y) → Prop) (S : Set (Mat Y)) : Prop :=
  E S ∧ ∀ M ∈ S, Seen T M

theorem Source.inside (s : Source E T) : Source (Inside T E) T := by
  refine ⟨⟨?_,?_⟩,⟨s.eval,fun _ h => seen h⟩,s.field⟩
  · exact fun h sub => ⟨s.rule.restrict h.1 sub,fun M hm => h.2 M (sub hm)⟩
  rintro U V W ⟨u,e⟩ h hv hw hW
  refine ⟨s.rule.extend u h hv hw hW,?_⟩
  intro M hM
  have h₀ : Seen U M := seen_back (hw.seen hv) (seen hM)
  apply Holant.Interpolation.cone_mono _ h₀
  rintro _ ⟨A,hA,rfl⟩
  exact e A hA

end Holant.Rank
