import Holant.MachineTransportSpace
import Holant.MachinePushing
import Holant.ClassicalDensity

/-!
# Recovering a matched slice algebra from a pure tensor

In the certifying frame, the supported push equations have exactly
the span of the shared matrix units as their solution. In an arbitrary
frame the result is its conjugate, independent of the complementary
flattening. The pure equations require no adjoints.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Transport
open Matrix Channel Oracle.Chart
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
variable {M : Blocks X Y} {F : Matrix (X × Y) Z ℂ}

theorem intrinsic (h : M.rho = F * Fᴴ) (D : Op X) :
    D ∈ space M ↔ D * support M = D ∧ Pushed F D := by
  rw [equivalent M,h]
  apply and_congr Iff.rfl

  constructor
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,(pure F D E).mp hE⟩
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,(pure F D Eᵀ).mpr (by rwa [Matrix.transpose_transpose])⟩

theorem supported (h : M.rho = F * Fᴴ) (g : (left M.rho).PosDef) (D : Op X) :
    D ∈ space M ↔ Pushed F D := by
  rw [intrinsic h,total,MatchedSpace.block_sum M g,Matrix.mul_one,and_iff_right rfl]

theorem arbitrary [DecidableEq Z] {U V : Op X} {S T : Op Y} {A B : Op Z}
    (h : M.rho = F * Fᴴ) (uv : U * V = 1) (vu : V * U = 1)
    (st : S * T = 1) (ts : T * S = 1) (ab : A * B = 1) (D : Op X) :
    D ∈ space M ↔
      U * D * V * (U * support M * V) = U * D * V ∧
      Pushed ((U ⊗ₖ S) * F * A) (U * D * V) := by
  rw [intrinsic h,Pushed.equivalent uv vu st ts ab]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hd
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * D),vu,Matrix.mul_one,
      Matrix.mul_assoc U D,hd]
  · intro hd
    have z := congrArg (fun N => V * N * U) hd
    simp only [← Matrix.mul_assoc,vu,Matrix.one_mul] at z
    simpa only [Matrix.mul_assoc,vu,Matrix.mul_one,Matrix.one_mul] using z

section Tensor

open Change
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {s : Finset I}

theorem change (f : Config D → ℂ) (A : Bundle D s (X × Y)) (h : M.rho = reduced f A)
    (L : Op X) : L ∈ space M ↔ L * support M = L ∧
      Pushed (unfoldAt f A (Bundle.view D sᶜ) rfl) L :=
  intrinsic h L

end Tensor
end Holant.Pauli.Transport
