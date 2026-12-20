import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformPrefixControlledSpan

/-! A point operator on the array is a point operator on its own port
tensored with the same spectator. This factorization also holds in the
matrix Hilbert space and for the full slot projector. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  (e : X × Y ≃ Z) (U : Matrix Z (A × B) ℂ) (V : Matrix X (A × C) ℂ) (R : Op Y)


def matrixIndex : (X × X) × (Y × Y) ≃ Z × Z :=
  (weave X X Y Y).trans (e.prodCongr e)

def portVector (B C : Type) [Fintype B] [Fintype C] (R : Op Y) : Y × Y → ℂ :=
  (factor B * (factor C)⁻¹) • pack R

def portSpectator (B C : Type) [Fintype B] [Fintype C] (R : Op Y) :=
  Matrix.vecMulVec (portVector B C R) (star (portVector B C R))

variable (action : ∀ A₀, (Slot.action U A₀).submatrix e e = Slot.action V A₀ ⊗ₖ R)

include action in
omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty A] [Nonempty B] in
theorem port_lift_entry (x : X × X) (y : Y × Y) (k : A × A) :
    lift U (matrixIndex e (x,y)) k = lift V x k * portVector B C R y := by
  have a := congrFun (column U k) (matrixIndex e (x,y))
  have b := congrFun (column V k) x
  have p := congrFun (congrFun (action (Splitting.unit k)) (x.1,y.1)) (x.2,y.2)
  change raw U (matrixIndex e (x,y)) k =
    Slot.action U (Splitting.unit k) (e (x.1,y.1)) (e (x.2,y.2)) at a
  change raw V x k = Slot.action V (Splitting.unit k) x.1 x.2 at b
  change Slot.action U (Splitting.unit k) (e (x.1,y.1)) (e (x.2,y.2)) =
    Slot.action V (Splitting.unit k) x.1 x.2 * R y.1 y.2 at p
  change factor B * raw U (matrixIndex e (x,y)) k =
    factor C * raw V x k * ((factor B * (factor C)⁻¹) * R y.1 y.2)
  rw [a,p,b]
  have hc : factor C ≠ 0 := (pos (B := C)).ne'
  field_simp

include action in
omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty A] [Nonempty B] in
theorem port_lift_expand (T : Op (A × A)) :
    (expand (lift U) T).submatrix (matrixIndex e) (matrixIndex e) =
      expand (lift V) T ⊗ₖ portSpectator B C R := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [expand,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,port_lift_entry e U V R action,star_mul',portSpectator,
    Matrix.vecMulVec_apply,Pi.star_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

include action in
omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty A] [Nonempty B] in
theorem port_space :
    (space U).submatrix (matrixIndex e) (matrixIndex e) = space V ⊗ₖ portSpectator B C R := by
  simpa only [expand,Matrix.mul_one,space] using port_lift_expand e U V R action 1

include action in
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem port_spectator_live (iso : Uᴴ * U = 1) : portSpectator B C R ≠ 0 := by
  intro zero
  have eq := port_space e U V R action
  rw [zero,Matrix.kronecker_zero] at eq
  have vanish : space U = 0 := by
    ext x y
    obtain ⟨p,rfl⟩ := (matrixIndex e).surjective x
    obtain ⟨q,rfl⟩ := (matrixIndex e).surjective y
    exact congrFun (congrFun eq p) q
  have t := space_trace U iso
  rw [vanish,Matrix.trace_zero] at t
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') t.symm

end Holant.Pauli.Slot.Hilbert
