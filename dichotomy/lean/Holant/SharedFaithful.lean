import Holant.SharedSpace

/-! Full support is equivalent to faithful action on the original tensor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable (A : Bundle B s X) (f : Config B → ℂ)

theorem slot_faithful [DecidableEq X] :
    (reduced f A).PosDef ↔ Function.Injective (fun M : Op X => slot A M f) := by
  constructor
  · intro hp M N he
    have hi := (reduced_psd f A).posDef_iff_isUnit.mp hp
    apply hi.mul_right_cancel
    rw [reduced,← Matrix.mul_assoc,← Matrix.mul_assoc,← unfold_slot,← unfold_slot]
    exact congrArg (fun z => unfoldAt z A (view B sᶜ) rfl * _) he
  intro hi
  apply (reduced_psd f A).posDef_iff_isUnit.mpr
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v w hv
  have e : vecMulVec (1 : X → ℂ) v = vecMulVec 1 w := by
    apply hi
    apply slot_cancel
    rw [Matrix.vecMulVec_mul,Matrix.vecMulVec_mul]
    exact congrArg _ hv
  funext i
  simpa using congrArg (fun T : Op X => T i i) e

omit [Fintype X] [∀ i, Nonempty (B i)] [∀ i, Fintype (B i)] [Fintype Y] in
theorem unfold_smul (J : Bundle B t Y) (h : t = sᶜ) (c : ℂ) :
    unfoldAt (c • f) A J h = c • unfoldAt f A J h := rfl

omit [Fintype X] in
theorem reduced_smul (c : ℂ) :
    reduced (c • f) A = (c * star c) • reduced f A := by
  rw [reduced,reduced,unfold_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]

theorem reduced_slot (M : Op X) :
    reduced (slot A M f) A = M * reduced f A * Mᴴ := by
  rw [reduced,reduced,unfold_slot,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Holant.Pauli.Change
