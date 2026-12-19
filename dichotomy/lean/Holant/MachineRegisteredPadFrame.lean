import Holant.MachineRegisteredPaddedCut
import Holant.ChannelFlagCoordinate

/-! The physical and computed terminal coordinates use the same
reciprocal frames after their slot carriers are padded. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.RegisteredCycle

open Matrix Channel.Filtration.Controlled
open scoped Classical

variable {K A B C X Y Z : Type} [Field K]
  [Fintype X] [Fintype Y] [Fintype Z]

def slotGauge (l : X ↪ A) (r : Y ↪ B) (M : Matrix X Y K) : Matrix A B K :=
  inc K l * M * (inc K r)ᵀ

theorem slotGauge_transpose (l : X ↪ A) (r : Y ↪ B) (M : Matrix X Y K) :
    (slotGauge l r M)ᵀ = slotGauge r l Mᵀ := by
  simp only [slotGauge,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem slotGauge_mul [Fintype B] (l : X ↪ A) (r : Y ↪ B) (t : Z ↪ C)
    (M : Matrix X Y K) (N : Matrix Y Z K) :
    slotGauge l r M * slotGauge r t N = slotGauge l t (M * N) := by
  calc
    _ = inc K l * M * ((inc K r)ᵀ * inc K r) * N * (inc K t)ᵀ := by
      simp only [slotGauge,Matrix.mul_assoc]
    _ = _ := by rw [inc_left,Matrix.mul_one,slotGauge,Matrix.mul_assoc (inc K l)]

theorem padPair_eq_slotGauge (l : X ↪ A) (r : Y ↪ A) (M : Matrix X Y K) :
    padPair l r M = slotGauge l r M := by
  ext a b
  by_cases left : a ∈ Set.range l
  · obtain ⟨x,rfl⟩ := left
    by_cases right : b ∈ Set.range r
    · obtain ⟨y,rfl⟩ := right
      rw [padPair_at,slotGauge,Matrix.mul_assoc,inc_at]
      have exactRight := inc_at r Mᵀ y x
      have eq : inc K r * Mᵀ = (M * (inc K r)ᵀ)ᵀ := by
        rw [Matrix.transpose_mul,Matrix.transpose_transpose]
      rw [eq,Matrix.transpose_apply] at exactRight
      exact exactRight.symm
    · have h := inc_out r (inc K l * M)ᵀ b right (l x)
      have eq : inc K r * (inc K l * M)ᵀ = (slotGauge l r M)ᵀ := by
        rw [slotGauge,Matrix.transpose_mul _ (inc K r)ᵀ,Matrix.transpose_transpose]
      rw [eq,Matrix.transpose_apply] at h
      rw [padPair,dite_eq_left ⟨x,rfl⟩,dite_eq_right right,h]
  · rw [padPair,dite_eq_right left,slotGauge,Matrix.mul_assoc,inc_out l _ a left]

theorem padPair_change {X' Y' : Type} [Fintype X'] [Fintype Y'] [Fintype A] [Fintype B]
    (l : X ↪ A) (r : Y ↪ A) (l' : X' ↪ B) (r' : Y' ↪ B)
    (M : Matrix X Y K) (U : Matrix X' X K) (V : Matrix Y' Y K) :
    padPair l' r' (U * M * Vᵀ) = slotGauge l' l U * padPair l r M * (slotGauge r' r V)ᵀ := by
  rw [padPair_eq_slotGauge,padPair_eq_slotGauge,slotGauge_transpose,slotGauge_mul,slotGauge_mul]

theorem slotGauge_support {X' : Type} [Fintype X'] [Fintype A] [Fintype B]
    (l : X ↪ A) (r : Y ↪ A) (l' : X' ↪ B) (M : Matrix X Y K)
    (U : Matrix X' X K) (V : Matrix X X' K) (inverse : V * U = 1) :
    slotGauge l l' V * slotGauge l' l U * padPair l r M = padPair l r M := by
  rw [padPair_eq_slotGauge,slotGauge_mul,slotGauge_mul,inverse,Matrix.one_mul]

end Holant.Oracle.Transfer.RegisteredCycle
