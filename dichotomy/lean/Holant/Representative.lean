import Holant.BoundaryFrame
import Holant.Sandwich
import Holant.OrbitLimit
import Holant.Noetherian

/-! Changes of basis, choice of the minimal representative, and the finite
test on it. The zero branch covers positive-sheet vanishing. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Directed
open Gauge Channel
variable {D X Y Z : Type} {a b c : ℕ}

def joinBundles (s : X ≃ (Fin a → D)) (t : Y ≃ (Fin b → D)) (r : Z ≃ (Fin c → D)) :
    X × Y × Z ≃ (Ends a b c → D) where
  toFun p := Sum.elim (s p.1) (Sum.elim (t p.2.1) (r p.2.2))
  invFun f := (s.symm (fun i => f (.inl i)), t.symm (fun i => f (.inr (.inl i))),
    r.symm (fun i => f (.inr (.inr i))))
  left_inv := by rintro ⟨x,y,z⟩; simp
  right_inv := by
    intro f
    funext i
    rcases i with i|i|i <;> simp

variable [Fintype D] [DecidableEq D] {T U : Four D}

theorem output_rotate [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (g : Test a b c)
    (u : Bool → Rot D) (s : X ≃ (Fin a → D)) (t : Y ≃ (Fin b → D)) (r : Z ≃ (Fin c → D)) :
    output g (rotate u T) s t r =
      move (bundleRot u (fun i => boundaryColor g (.inl i)) s)
        (bundleRot u (fun i => boundaryColor g (.inr (.inl i))) t)
        (bundleRot u (fun i => boundaryColor g (.inr (.inr i))) r) (output g T s t r) := by
  funext x y z
  unfold output move
  rw [test_frame, ← (joinBundles s t r).sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type]
  rfl

theorem rotate_ordinary (h : Ordinary T) (u : Bool → Rot D) : Ordinary (rotate u T) := by
  classical
  intro a b c g X Y Z _ _ _ s t r
  rw [output_rotate]
  exact pass_move (h a b c g X Y Z s t r) _ _ _

theorem ordinary_rotate_iff (u : Bool → Rot D) : Ordinary (rotate u T) ↔ Ordinary T :=
  ⟨fun h => by simpa only [rotate_inv] using rotate_ordinary h (fun i => (u i)⁻¹),
    fun h => rotate_ordinary h u⟩

theorem ordinary_same {V : Four D} (hu : U ∈ closure (orbit T))
    (hv : V ∈ closure (orbit T)) (bu : Balanced U) (bv : Balanced V) :
    Ordinary U ↔ Ordinary V := by
  obtain ⟨u,rfl⟩ := balanced_unique hu hv bu bv
  exact (ordinary_rotate_iff _).symm

theorem passes_iff_at (hu : U ∈ closure (orbit T)) (bu : Balanced U) :
    PassesBase T ↔ U = 0 ∨ Ordinary U := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (h U hu bu)
  · intro h V hv bv hn
    rcases h with e | h
    · obtain ⟨u,he⟩ := balanced_unique hu hv bu bv
      apply (hn _).elim
      rw [← he, ← energy_eq_zero_iff, rotate_energy, energy_eq_zero_iff]
      exact e
    · exact (ordinary_same hu hv bu bv).mp h

theorem finite_at_minimum (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset (TestIndex D), ∀ T U : Four D, U ∈ closure (orbit T) →
      (∀ V ∈ closure (orbit T), energy U ≤ energy V) →
      (PassesBase T ↔ U = 0 ∨ ∀ e ∈ s, e.Checks U) := by
  obtain ⟨s,hs⟩ := ordinary_finite D
  exact ⟨s,fun _ _ hu hmin => by rw [passes_iff_at hu (minimum_balanced hu hmin),hs]⟩

theorem passes_iff_exists :
    PassesBase T ↔ ∃ V ∈ closure (orbit T), Balanced V ∧ (V = 0 ∨ Ordinary V) := by
  constructor
  · intro h
    obtain ⟨v,hv,bv,_⟩ := balanced_exists T
    exact ⟨v,hv,bv,(passes_iff_at hv bv).mp h⟩
  · rintro ⟨v,hv,bv,h⟩
    exact (passes_iff_at hv bv).mpr h

end Holant.Directed
