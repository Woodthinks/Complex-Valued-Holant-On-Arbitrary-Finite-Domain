import Holant.ChannelFlagBudget
import Holant.ChannelFlagSignedDoubled

/-! Signed-path bounds are inherited by regular covers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


variable {L : Type} {τ : L → J} {E : Links K X} {Seed : J → Prop}
    {D : Links K (fun j => X (τ j))} {P : L → Prop}

abbrev above (τ : L → J) (i : L × Bool) := (τ i.1,i.2)

theorem Projects.lifted (h : Projects τ E Seed D P)
    {k l : L × Bool} {M : Map K (X (τ k.1)) (X (τ l.1))}
    (hw : Walk (doubled D P) k l M) : Walk (doubled E Seed) (above τ k) (above τ l) M := by
  refine Walk.rec (E := doubled D P)
    (motive := fun i j B _ => Walk (doubled E Seed) (above τ i) (above τ j) B)
    (fun _ => .one _) ?_ (fun _ ih => .reverse ih) (fun _ _ h₁ h₂ => .product h₁ h₂) hw
  intro i j A e
  exact .step _ _ _ ⟨h.free e.1, e.2.imp (h.1 _ _ _ _ _) (h.1 _ _ _ _ _)⟩

theorem Projects.signed (h : Projects τ E Seed D P) {N : ℕ} (hb : SignedBudget E Seed N) :
    SignedBudget D P N := by
  refine ⟨hb.1,fun i j => ?_⟩
  obtain ⟨s,hs,hm⟩ := hb.2 (above τ i) (above τ j)
  exact ⟨s,hs,fun M e => hm M (h.lifted e)⟩

end Holant.Channel.Filtration.Link
