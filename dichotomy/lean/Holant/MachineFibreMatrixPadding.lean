import Holant.MachineRegisteredPaddedCut
import Holant.ChannelFlagCoordinate

/-! Padding a rectangular pair is an ordinary split embedding.
Transporting both letters before padding preserves every entry. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.RegisteredCycle
open Matrix Channel.Filtration.Controlled
open scoped Classical

variable {A B X Y Z K : Type} (l : A ↪ Z) (r : B ↪ Z)

theorem padPair_inc [Field K] [Fintype A] [Fintype B] [DecidableEq Z] (M : Matrix A B K) :
    padPair l r M = inc K l * M * (inc K r)ᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  by_cases hi : i ∈ Set.range l
  · obtain ⟨a,rfl⟩ := hi
    rw [inc_at]
    change _ = (M * (inc K r)ᵀ)ᵀ j a
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    by_cases hj : j ∈ Set.range r
    · obtain ⟨b,rfl⟩ := hj
      rw [padPair_at,inc_at,Matrix.transpose_apply]
    · rw [inc_out r _ _ hj,padPair,dite_eq_left ⟨a,rfl⟩,dite_eq_right hj]
  · rw [inc_out l _ _ hi,padPair,dite_eq_right hi]

theorem padPair_retype [Zero K] (f : X ≃ A) (g : Y ≃ B) (M : Matrix A B K) :
    padPair (f.toEmbedding.trans l) (g.toEmbedding.trans r) (M.submatrix f g) =
      padPair l r M := by
  ext i j
  by_cases hi : i ∈ Set.range l
  · obtain ⟨a,rfl⟩ := hi
    obtain ⟨x,rfl⟩ := f.surjective a
    by_cases hj : j ∈ Set.range r
    · obtain ⟨b,rfl⟩ := hj
      obtain ⟨y,rfl⟩ := g.surjective b
      exact (padPair_at (f.toEmbedding.trans l) (g.toEmbedding.trans r) _ x y).trans
        (padPair_at l r M (f x) (g y)).symm
    · have h : j ∉ Set.range (g.toEmbedding.trans r) := by
        rintro ⟨y,e⟩
        exact hj ⟨g y,e⟩
      rw [padPair,dite_eq_left ⟨x,rfl⟩,dite_eq_right h,
        padPair,dite_eq_left ⟨f x,rfl⟩,dite_eq_right hj]
  · have h : i ∉ Set.range (f.toEmbedding.trans l) := by
      rintro ⟨x,e⟩
      exact hi ⟨f x,e⟩
    rw [padPair,dite_eq_right h,padPair,dite_eq_right hi]

end Holant.Oracle.Transfer.RegisteredCycle
