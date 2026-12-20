import Holant.MachineFibreLineAction
import Holant.ClassicalRoutePureBridge
import Holant.MachineRelayStep

/-! The projector transferred by a pure pair is the reflected projector
at its other endpoint. This calculation uses the actual two-sided inverse
from the paired physical row. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart Oracle.Transfer Slot.Toral
open scoped Classical Kronecker ComplexOrder

variable {X Y D B : Type} [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B]

omit [Fintype D] in
theorem lift_swap (U : Matrix D (X × B) ℂ) :
    (lift U).submatrix (Equiv.prodComm D D) (Equiv.prodComm X X) = (lift U)ᵀᴴ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  change factor B * raw U (j,i) (b,a) = star (factor B * raw U (i,j) (a,b))
  rw [star_mul,real,mul_comm (star (raw U (i,j) (a,b)))]
  apply congrArg (factor B * ·)
  have col (p : X × X) (q : D × D) :
      raw U q p = Slot.action U (Matrix.single p.1 p.2 1) q.1 q.2 :=
    congrFun (column U p) q
  rw [col,col]
  have h := congrFun (congrFun (Slot.action_star U (Matrix.single a b 1)) j) i
  simpa only [Matrix.conjTranspose_apply,Matrix.conjTranspose_single,star_one] using h.symm

omit [Fintype D] in
theorem swap_expand (U : Matrix D (X × B) ℂ) (P : Op (X × X)) :
    lineSide true (lift U * P * (lift U)ᴴ) = (lift U)ᵀᴴ * lineSide true P * (lift U)ᵀ := by
  let d := Equiv.prodComm D D
  let e := Equiv.prodComm X X
  change (lift U * P * (lift U)ᴴ).submatrix d d =
    (lift U)ᵀᴴ * P.submatrix e e * (lift U)ᵀ
  have left : (lift U).submatrix d e = (lift U)ᵀᴴ := lift_swap U
  have right : (lift U)ᴴ.submatrix e d = (lift U)ᵀ := by
    rw [← Matrix.conjTranspose_submatrix,left,Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.submatrix_mul_equiv _ _ d e d,
    ← Matrix.submatrix_mul_equiv _ _ d e e,left,right]

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem pass_action {M : Matrix X Y ℂ} (Z : Matrix Y X ℂ)
    (inv : M * Z = 1) (h : Proportional M) (P : Op (X × X)) :
    Relay.pass M Z P = lineSide true ((adjointAction M)ᴴ * P * adjointAction M) := by
  have eq : Z = (normFactor M)⁻¹ • Mᴴ := by
    have one : ((normFactor M)⁻¹ • Mᴴ) * M = 1 := by
      rw [Matrix.smul_mul,h.factor.2.2,inv_smul_smul₀ h.factor.1.ne']
    rw [← Matrix.one_mul Z,← one,Matrix.mul_assoc,inv,Matrix.mul_one]
  subst Z
  let e := Equiv.prodComm Y Y
  let f := Equiv.refl (X × X)
  have left : Relay.turn M ((normFactor M)⁻¹ • Mᴴ) = (adjointAction M)ᴴ.submatrix e f := by
    ext ⟨a,b⟩ ⟨i,j⟩
    change M j a * ((normFactor M)⁻¹ * star (M i b)) =
      star ((normFactor M)⁻¹ * (M i b * star (M j a)))
    rw [star_mul,star_inv₀,(IsSelfAdjoint.of_nonneg h.factor.1.le).star_eq,star_mul,star_star]
    ac_rfl
  have right : Relay.turn Mᵀ ((normFactor M)⁻¹ • Mᴴ)ᵀ = (adjointAction M).submatrix f e := by
    ext ⟨i,j⟩ ⟨a,b⟩
    change M i b * ((normFactor M)⁻¹ * star (M j a)) =
      (normFactor M)⁻¹ * (M i b * star (M j a))
    ac_rfl
  rw [Relay.pass,left,right]
  change (adjointAction M)ᴴ.submatrix e f * P.submatrix f f * (adjointAction M).submatrix f e =
    ((adjointAction M)ᴴ * P * adjointAction M).submatrix e e
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

end Holant.Pauli.Slot.Hilbert
