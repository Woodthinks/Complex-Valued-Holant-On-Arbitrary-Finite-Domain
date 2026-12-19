import Holant.ChannelFlagScanSpace
import Holant.ChannelFlagQRStep
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Product and dual filtrations
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

variable (G : View K X) (H : View K Y) (I : View K Z)

def View.pair : View K (X × Y) where
  g := ⟨G.g.val ⊗ₖ H.g.val,G.g.inv ⊗ₖ H.g.inv,by
    rw [← mul_kronecker_mul,G.g.val_inv,H.g.val_inv,one_kronecker_one],by
    rw [← mul_kronecker_mul,G.g.inv_val,H.g.inv_val,one_kronecker_one]⟩
  w x := G.w x.1 + H.w x.2

def View.dual : View K X := ⟨Triangular.flip G.g⁻¹,-G.w⟩

theorem View.twice : G.dual.dual = G := by
  change View.mk G.g (- - G.w) = G
  simp

theorem View.product (A : Op K X) (B : Op K Y) :
    conj (G.pair H).g (A ⊗ₖ B) = conj G.g A ⊗ₖ conj H.g B := by
  simp only [conj,pair,← mul_kronecker_mul]

theorem View.adjoint (A : Op K X) :
    conj G.dual.g Aᵀ = (conj G.g A)ᵀ := by
  change G.g.invᵀ * Aᵀ * G.g.valᵀ = _
  simp only [conj,transpose_mul,Matrix.mul_assoc]

theorem View.trace (A : Op K X) : Matrix.trace (conj G.g A) = Matrix.trace A := by
  rw [conj,Matrix.trace_mul_comm,← Matrix.mul_assoc,G.g.inv_val,Matrix.one_mul]

theorem conjugate_add (A B : Op K X) :
    conj G.g (A+B) = conj G.g A + conj G.g B := by simp [conj,add_mul,mul_add]

theorem conjugate_scalar (A : Op K X) (c : K) :
    conj G.g (c • A) = c • conj G.g A := by simp [conj]

variable {G H I} {A : Op K X} {B : Op K Y} {r s : ℝ}

theorem pair_layer (ha : A ∈ layer G r) (hb : B ∈ layer H s) :
    A ⊗ₖ B ∈ layer (G.pair H) (r+s) := by
  change Bound _ _ _ _
  rw [View.product]
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have h₁ := bound ha i k (left_ne_zero_of_mul e)
  have h₂ := bound hb j l (right_ne_zero_of_mul e)
  change G.w i + H.w j - (G.w k + H.w l) ≤ _
  linarith

theorem dual_layer (ha : A ∈ layer G r) : Aᵀ ∈ layer G.dual r := by
  change Bound _ _ _ _
  rw [View.adjoint]
  intro i j h
  change -G.w i - -G.w j ≤ r
  linarith [bound ha j i h]

theorem Stable.pair (ha : Stable G A) (hb : Stable H B) : Stable (G.pair H) (A ⊗ₖ B) := by
  simpa [Stable] using pair_layer (show A ∈ layer G 0 from ha) (show B ∈ layer H 0 from hb)

theorem Stable.dual (ha : Stable G A) : Stable G.dual Aᵀ := dual_layer ha

@[elab_as_elim]
theorem kron_induct {P : Op K (X × Y) → Prop} (A : Op K (X × Y))
    (h₀ : P 0) (h₁ : ∀ A B, P A → P B → P (A+B)) (h₂ : ∀ A B, P (A ⊗ₖ B)) :
    P A := by
  refine Matrix.induction_on' A h₀ h₁ ?_
  rintro ⟨i,j⟩ ⟨k,l⟩ c
  rw [← mul_one c,← single_kronecker_single]
  exact h₂ _ _


end ReplayOp
end Holant.Channel.Filtration