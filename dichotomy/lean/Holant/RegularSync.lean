import Holant.RegularCover
import Holant.RegularGrade

/-!
# A synchronized grading on a bounded regular cover

Every edge carries a list of tests, read in a possibly different order
at its two ends. The symmetric group of the list suffices as deck group.
One simultaneous linear combination preserves all separations.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular
open Physical
open scoped Classical

variable {W C D K B : Type} {I : W → Type} [Field K] [∀ v, Fintype (I v)]
    (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I)
    (σ : C × Bool → Equiv.Perm B) (w : C → B → D → ℝ)

def Coherent := ∀ v (r : I v → D), f v r ≠ 0 → ∀ t,
    ∑ j, signed (dual pin v j) (w (edge pin v j) (σ (pin ⟨v,j⟩) t) (r j)) = 0

def Distinguish := ∀ c i j, (∀ t, w c t i = w c t j) ↔ p c i = p c j

def weights (t : B) (c : Equiv.Perm B × C) (i : D) := w c.2 (c.1 t) i

theorem lifted_fixed (h : Coherent pin f σ w) (t : B) :
    Fixed (pinUp pin σ) (copies (Equiv.Perm B) f) (weights w t) := by
  rintro ⟨γ,v⟩ r hr
  exact h v r hr (γ t)

theorem lifted_separation (h : Distinguish p w) (a : Equiv.Perm B × C) (i j : D) :
    (∀ t, weights w t a i = weights w t a j) ↔ p a.2 i = p a.2 j := by
  rw [← h a.2 i j]
  exact ⟨fun k u => by simpa [weights] using k (a.1.symm u),
    fun k t => k (a.1 t)⟩

variable [Fintype B] [Fintype C] [Fintype D]

theorem synchronized (h : Coherent pin f σ w) (g : Distinguish p w) :
    Graded (pinUp pin σ) (fun c => p c.2) (copies (Equiv.Perm B) f) :=
  joint_grading _ _ _ (weights w) (lifted_fixed pin f σ w h) (lifted_separation p w g)

theorem small_cover (h : Coherent pin f σ w) (g : Distinguish p w)
    {n : ℕ} (hb : Fintype.card B ≤ n) :
    ∃ (Γ : Type) (_ : _root_.Group Γ) (_ : Fintype Γ) (u : C × Bool → Γ),
      Fintype.card Γ ≤ n.factorial ∧
      Graded (pinUp pin u) (fun c => p c.2) (copies Γ f) := by
  refine ⟨Equiv.Perm B,inferInstance,inferInstance,σ,?_,synchronized pin p f σ w h g⟩
  rw [Fintype.card_perm]
  exact Nat.factorial_le hb

end Holant.Channel.Filtration.Regular
