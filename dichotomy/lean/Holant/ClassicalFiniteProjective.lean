import Holant.ClassicalFiniteLift

/-!
# Projective finite forms with weight constraints

The conjugating frame is common to every element. The individual
rescaling factors have modulus one and make all determinants one.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

def ProjectiveCover (M : Menu) (X : Type) [Fintype X] [DecidableEq X] (e : ℕ) : Prop :=
  ∀ (S : Set (Op X)) (L : Type) (ℓ : X → L),
    System S e →
    (∀ A ∈ S, ∀ x y z, A x z ≠ 0 → A y z ≠ 0 → ℓ x = ℓ y) →
    ∃ V : Rot X, Preserves ℓ V.val ∧
      ∀ A ∈ S, ∃ c : ℂ, c ≠ 0 ∧ star c * c = 1 ∧ (c • A).det = 1 ∧
        ∀ x y, (V.val * (c • A) * V.valᴴ) x y ∈ M.values

theorem Covers.projective {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {M : Menu} {e : ℕ} (h : Covers M X (e * Fintype.card X)) (he : 0 < e) :
    ProjectiveCover M X e := by
  intro S L ℓ g hl
  let G := g.group he
  have m (U : G) (x y z : X) (u : U.val.val x z ≠ 0) (v : U.val.val y z ≠ 0) :
      ℓ x = ℓ y := by
    obtain ⟨_,A,ha,c,r⟩ := U.property
    rw [r,Matrix.smul_apply] at u v
    exact hl A ha x y z (fun t => u (by rw [t,smul_zero])) (fun t => v (by rw [t,smul_zero]))
  obtain ⟨V,hV,w⟩ := h G L ℓ (fun U => g.power U.property) m
  refine ⟨V,hV,fun A ha => ?_⟩
  obtain ⟨c,nz,u,d⟩ := System.normalized A (g.unit A ha)
  have hu : (c • A)ᴴ * (c • A) = 1 := by
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,g.unit A ha,
      smul_smul,u,one_smul]
  let U : Rot X := ⟨c • A,Matrix.mem_unitaryGroup_iff'.mpr hu⟩
  exact ⟨c,nz,u,d,w ⟨U,d,A,ha,c,rfl⟩⟩

theorem uniform_projective (d N : ℕ) :
    ∃ M : Menu, ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (e : ℕ),
      Fintype.card X ≤ d → 0 < e → e ≤ N → ProjectiveCover M X e := by
  obtain ⟨M,h⟩ := uniform d (N * d)
  refine ⟨M,?_⟩
  intro X _ _ _ e hd he hn
  exact (h X _ hd (Nat.mul_pos he Fintype.card_pos) (Nat.mul_le_mul hn hd)).projective he

end FiniteForm

end Holant.Pauli

