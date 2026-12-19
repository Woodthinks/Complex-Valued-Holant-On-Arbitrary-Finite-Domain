import Holant.ChannelFlagNearEdge

/-! The signed double cover of a system of undirected matrix links.
Each physical link joins the chosen orientations. Its dual joins
the opposite ones, in the same order. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


abbrev Doubled (X : J → Type) (i : J × Bool) := X i.1

def doubled (E : Links K X) (Seed : J → Prop) : Edges K (Doubled X) :=
  fun i j M => ¬Tether E Seed i.1 ∧
    (E i.1 j.1 i.2 j.2 M ∨ E i.1 j.1 (!i.2) (!j.2) M.dual)

def doubles (g : Frames K X) : Frames K (Doubled X) := fun i => face i.2 (g i.1)
def turns (w : ∀ i,X i → ℝ) (j : J × Bool) := turn j.2 (w j.1)

omit [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] in
theorem negative_turn (w : ∀ i,X i → ℝ) (i : J) (a : Bool) :
    -turn (!a) (w i) = turn a (w i) := by
  funext x
  cases a <;> simp [turn,signed]

variable {E : Links K X} {Seed : J → Prop} {w : ∀ i,X i → ℝ} {g : Frames K X}

theorem kept_face (h : Kept E w g) {i j : J} {a b : Bool} {M : Map K (X i) (X j)}
    (e : E i j (!a) (!b) M.dual) :
    Filtered (turn a (w i)) (turn b (w j)) (framedAt g a b M) := by
  have ht := (h i j _ _ _ e).dual
  rw [negative_turn,negative_turn] at ht
  unfold framedAt at ht
  rw [← mate_face,← mate_face,Map.framed_dual,Map.dual_dual] at ht
  exact ht

theorem Kept.doubled (h : Kept E w g) (i j : J × Bool)
    (M : Map K (Doubled X i) (Doubled X j)) (e : Link.doubled E Seed i j M) :
    Filtered (turns w i) (turns w j) (twist (X := Doubled X) (i := i) (j := j) (doubles g) M) :=
  e.2.elim (fun h₁ => h _ _ _ _ _ h₁) (fun h₁ => kept_face h h₁)

theorem Kept.compatible (h : Kept E w g) :
    (paths (reframe (doubles g) (Link.doubled E Seed))).Compatible (turns w) := by
  intro i j M ht
  refine walk_filtered (E := reframe (doubles g) (Link.doubled E Seed)) ?_ ht
  rintro i j _ ⟨A,hA,rfl⟩
  exact h.doubled i j A hA

end Holant.Channel.Filtration.Link
