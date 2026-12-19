import Holant.ChannelFlagSignedWalk
import Holant.ChannelFlagSignedSteps

/-! Equivariant descent of doubled splittings by the odd-characteristic midpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


def pairedMid (B : Frames K (Doubled X)) : Frames K X :=
  fun i => midpoint (B (i,false)) (mate (B (i,true)))

variable {w : ∀ i,X i → ℝ} {B : Frames K (Doubled X)}
  (h : ∀ i,Near (turns w i) (B i).val)
  (hp : 2 < ringChar K)

include h in
theorem flip_near (i : J) (a : Bool) :
    Near (turn a (w i)) (mate (B (i,!a))).val := by
  have ht := (h (i,!a)).dual
  change Near (-turn (!a) (w i)) _ at ht
  rw [negative_turn] at ht
  exact ht

include h hp in
theorem mid_face (i : J) (a : Bool) :
    face a (pairedMid B i) = midpoint (B (i,a)) (mate (B (i,!a))) := by
  cases a
  · rfl
  change mate (midpoint (B (i,false)) (mate (B (i,true)))) =
    midpoint (B (i,true)) (mate (B (i,false)))
  rw [mate_midpoint,mate_mate]
  exact midpoint_symm hp (flip_near h i true) (h (i,true))

include h in
theorem paired_near (i : J) : Near (w i) (pairedMid B i).val :=
  (h (i,false)).mid (flip_near h i false)

variable {E : Links K X} {Seed : J → Prop} {g : Frames K X}

def Leads (E : Links K X) (Seed : J → Prop) (g : Frames K X)
    (w : ∀ i,X i → ℝ) (B : Frames K (Doubled X)) :=
  ∀ i j M, doubled E Seed i j M →
    Intertwines (turns w i) (turns w j) (twist (X := Doubled X) (i := i) (j := j) (doubles g) M) (B i) (B j)

include h hp in
theorem Leads.paired (hl : Leads E Seed g w B) (hk : Kept E w g)
    {i j : J} {a b : Bool} {M : Map K (X i) (X j)} (e : E i j a b M)
    (ht : ¬Tether E Seed i) :
    Intertwines (turn a (w i)) (turn b (w j)) (framedAt g a b M)
      (face a (pairedMid B i)) (face b (pairedMid B j)) := by
  rw [mid_face h hp,mid_face h hp]
  have h₁ : Intertwines (turn a (w i)) (turn b (w j)) (framedAt g a b M)
      (B (i,a)) (B (j,b)) := hl (i,a) (j,b) M ⟨ht,.inl e⟩
  have h₂ : doubled E Seed (i,!a) (j,!b) M.dual := by
    refine ⟨ht,.inr ?_⟩
    change E i j (!(!a)) (!(!b)) M.dual.dual
    simpa only [Bool.not_not,Map.dual_dual] using e
  have h₃ := (hl _ _ _ h₂).dual (hk.doubled _ _ _ h₂)
  change Intertwines (-turn (!a) (w i)) (-turn (!b) (w j))
    (framed (face (!a) (g i)) (face (!b) (g j)) M.dual).dual
    (mate (B (i,!a))) (mate (B (j,!b))) at h₃
  rw [negative_turn,negative_turn,← mate_face,← mate_face,Map.framed_dual,Map.dual_dual] at h₃
  exact h₁.midpoint h₃

end Holant.Channel.Filtration.Link
