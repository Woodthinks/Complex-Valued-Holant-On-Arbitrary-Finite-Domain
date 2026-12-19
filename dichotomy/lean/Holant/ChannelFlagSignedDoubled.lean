import Holant.ChannelFlagSignedHalf

/-! Simultaneous splitting of all signed links. The two possible local
orientations of a single carrier can occur in the same component. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


def SignedBudget (E : Links K X) (Seed : J → Prop) (N : ℕ) :=
  2 ≤ N ∧ (paths (doubled E Seed)).Limited N

variable {E : Links K X} {Seed : J → Prop} {w : ∀ i,X i → ℝ} {g : Frames K X}

theorem signed_split {N : ℕ} (hb : SignedBudget E Seed N) (hp : N < ringChar K)
    (h : Kept E w g) (hz : ∀ i, Seed i → ∀ x,w i x = 0) :
    ∃ B : Frames K X, (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧ Fixed E w (B*g) := by
  obtain ⟨B,hB,he⟩ := Network.averaged (twist_limited (doubles g) hb.2) hp h.compatible
  have hlead : Leads E Seed g w B := fun i j M hm =>
    he i j _ (Walk.step _ _ _ ⟨M,hm,rfl⟩)
  refine ⟨pairedMid B,fun i => Triangular.down_iso (paired_near hB i).1,?_⟩
  intro i j a b M e x y ht
  by_cases hl : Tether E Seed i
  · have hr := hl.arrive e
    exact ((turned_zero b).mpr (hr.zero h hz) x).trans
      ((turned_zero a).mpr (hl.zero h hz) y).symm
  have h₀ := (hlead.paired hB (hb.1.trans_lt hp) h e hl).equation
  have heq : (framedAt (pairedMid B * g) a b M).val =
      grade (turn a (w i)) (turn b (w j)) (framedAt g a b M).val := by
    rw [← h₀]
    simp only [framedAt,framed,Pi.mul_apply,face_mul,Units.val_mul,
      Matrix.mul_assoc]
    rfl
  by_contra hn
  exact ht (by simp only [heq,grade,Matrix.of_apply,hn,ite_false])

end Holant.Channel.Filtration.Link
