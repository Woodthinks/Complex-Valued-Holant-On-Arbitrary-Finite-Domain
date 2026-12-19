import Holant.SixShapes
import Holant.SixInteraction
import Holant.SixPurify

/-! A finite cover of nonzero diagrams by families satisfying the mixed
ordinary identity on every ordered pair. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]

open Cook.Directed
variable {C D : Type} {R : Rules C D}

theorem Rules.pieces (h : R.tests) (hp : R.powers) (hs : R.scales)
    (P : Placement C D X) (Q : Placement C D Y) :
    ∃ (J : Type) (_ : Fintype J) (U : J → Set (Op (X × Y))),
      (∀ G ∈ R.atPort (P.pair Q), G ≠ 0 → ∃ j, G ∈ U j) ∧
      ∀ j, ∀ M ∈ U j, ∀ N ∈ U j, Passes (M * Nᴴ) := by
  let S := Sizes (maxAxis X Y)
  let A (s : S) := Shaped X Y (X × Y) s
  have H (s : S) :
      ∃ (J : Type) (_ : Fintype J) (g : A s → J),
        ∀ T W, g T = g W → On R P Q T → On R P Q W → Aligned T W :=
    Rules.aligned h hp P Q _ _ _
  choose J t g hg using H
  let U (j : Σ s, J s) : Set (Op (X × Y)) :=
    {M | ∃ (T : A j.1), g j.1 T = j.2 ∧ On R P Q T ∧ ∃ z : ℂ, z ≠ 0 ∧ z • M = T.ket}
  refine ⟨Σ s, J s, inferInstance,U,?_,?_⟩
  · intro G hG hne
    obtain ⟨z,hz,m,u,v,w,T,he⟩ := Rules.purification h hp hs hG hne
    obtain ⟨s,W,hW⟩ := T.size
    have ew := he.trans hW
    have ha := hs hG z
    rw [ew] at ha
    exact ⟨⟨s,g s W⟩,W,rfl,ha,z,hz,ew⟩
  rintro ⟨s,j⟩ M ⟨T,hT,h₁,z,hz,he⟩ N ⟨W,hW,h₂,w,hw,he'⟩
  have hh := (hg s T W (hT.trans hW.symm) h₁ h₂).test
  rw [← he,← he',Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hh
  exact Rules.passes_of_scale (mul_ne_zero hz (star_ne_zero.mpr hw)) hh

end Holant.Six
