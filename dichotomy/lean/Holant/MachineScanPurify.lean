import Holant.MachineScanStage

/-! Turning two partial traces into input legs. The resulting
rectangular array is a purification of the full retained operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


abbrev Output (X Y : Type) := Y × Pair X
abbrev Input (X R : Type) := (R × X) × Blank X

def place (e : X ≃ Y × R) : Output X Y × (R × X) ≃ Reordered X where
  toFun z := (z.1.2.1,(e.symm (z.1.1,z.2.1),z.2.2),z.1.2.2)
  invFun z := (((e z.2.1.1).1,z.1,z.2.2),(e z.2.1.1).2,z.2.1.2)
  left_inv := by rintro ⟨⟨x,y,z⟩,r,t⟩; simp
  right_inv := by rintro ⟨x,⟨y,z⟩,t⟩; simp

def expose (e : X ≃ Y × R) (M : Matrix (Reordered X) (Blank X) K) :
    Matrix (Output X Y) (Input X R) K :=
  Matrix.of fun i j => M (place e (i,j.1)) j.2

def array (e : X ≃ Y × R) (Q A B : Matrix (Pair X) (Pair X) K) (f : X → K) :=
  expose e (stage₂ Q A B f)

variable [Fintype R] (e : X ≃ Y × R)

def close (M : Channel.Op (Reordered X)) : Channel.Op (Output X Y) :=
  left (M.submatrix (place e) (place e))

omit [DecidableEq X] in
theorem gram (M : Matrix (Reordered X) (Blank X) ℂ) :
    expose e M * (expose e M)ᴴ = close e (M * Mᴴ) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

omit [DecidableEq X] in
theorem close_sum (L : I → Channel.Op (Reordered X)) :
    close e (∑ i, L i) = ∑ i, close e (L i) := by
  ext i j
  simp only [close,left,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

open Slot.Spread
def observe (e : X ≃ Y × R) (M : Channel.Op (Pair X)) : Channel.Op (Y × X) :=
  let p := (Mixing.across Y X R).trans (e.symm.prodCongr (Equiv.refl X))
  left (M.submatrix p p)

theorem close_one (E : Channel.Op X) (A L : Channel.Op (Pair X)) :
    close e (E ⊗ₖ influx A L E) =
      (E ⊗ₖ observe e (carry A E L)).submatrix (Center.rotate X Y X) (Center.rotate X Y X) := by
  ext ⟨x,y,z⟩ ⟨i,j,k⟩
  change (∑ t : R × X, E y j * (influx A L E)
    ((e.symm (x,t.1),t.2),z) ((e.symm (i,t.1),t.2),k)) =
    E y j * ∑ r : R, ∑ t : X, (influx A L E) ((e.symm (x,r),t),z) ((e.symm (i,r),t),k)
  simp only [Fintype.sum_prod_type,Finset.mul_sum]

variable {E : I → Channel.Op X} {A B : Channel.Op (Pair X)}

theorem purified (h : Conditional.Sectors E) (a : Aᴴ = A) (b : Bᴴ = B) (f : X → ℂ) :
    array e (Register.control E E) A B f * (array e (Register.control E E) A B f)ᴴ =
      Center.retain E (fun i => observe e
        (state A B (E i) (vecMulVec (E i *ᵥ f) (star (E i *ᵥ f))))) := by
  rw [array,gram,paired₂ h a b,close_sum,Center.retain,Register.control]
  simp only [close_one,state]
  ext i j
  simp [Matrix.sum_apply]

end Holant.Oracle.Chart.Purify
