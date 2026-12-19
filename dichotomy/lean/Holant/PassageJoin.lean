import Holant.SharedMoves

/-! Concatenation with the inverse square root of the middle density.
Both endpoint marginals and both normalized maps are exact. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}

namespace Passage
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def join (V : K → Matrix X Y ℂ) (W : L → Matrix Y Z ℂ) :=
  compose V (normalized W)

omit [Fintype X] [DecidableEq X] in
theorem evaluate (B : Op Z) :
    applyK (join V W) B = applyK V (phi W B) := applyK_compose _ _ _

omit [Fintype X] [DecidableEq X] in
theorem first (hw : Supported W) : sigma (join V W) = sigma V := by
  rw [sigma,evaluate,phi_one hw]
  rfl

theorem reversed (he : sigma (adj V) = sigma W) (k : K × L) :
    adj (join V W) k = join (adj W) (adj V) k.swap := by
  change (V k.1 * ((root (sigma W))⁻¹ * W k.2))ᴴ =
    (W k.2)ᴴ * ((root (sigma (adj V)))⁻¹ * (V k.1)ᴴ)
  rw [he,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(root_psd _).isHermitian.inv.eq,
    Matrix.mul_assoc]

theorem backwards (he : sigma (adj V) = sigma W) (B : Op X) :
    applyK (adj (join V W)) B = applyK (adj W) (phi (adj V) B) := by
  rw [← evaluate]
  exact Fintype.sum_equiv (Equiv.prodComm K L) _ _ fun k => by rw [reversed he]; rfl

theorem second (hv : Supported V) (he : sigma (adj V) = sigma W) :
    sigma (adj (join V W)) = sigma (adj W) := by
  rw [sigma,backwards he,phi_one hv.adjoint]
  rfl

theorem supported (hv : Supported V) (hw : Supported W) (he : sigma (adj V) = sigma W) :
    Supported (join V W) := ⟨by rw [second hv he]; exact hw.source,
      by rw [first hw]; exact hv.target⟩

theorem forward (hw : Supported W) (B : Op Z) :
    phi (join V W) B = phi V (phi W B) := by
  rw [phi_eq,first hw,evaluate,phi_eq V]

theorem reverse (hv : Supported V) (he : sigma (adj V) = sigma W) (B : Op X) :
    phi (adj (join V W)) B = phi (adj W) (phi (adj V) B) := by
  rw [phi_eq,second hv he,backwards he,phi_eq (adj W)]

end Passage
end Holant.Channel
