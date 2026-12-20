import Holant.ResidueRegisteredContainment
import Holant.ClassicalUniformPrefixValue
import Holant.ClassicalLiftBridge

/-! Both packet and scalar centers fix the embedded identity.
A product transition can only transmit this identity direction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Toral Holant.ClassicalSum.Cycle.Transition
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X A B J K I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype I] [AddCommGroup I]
  {U : Matrix X (A × B) ℂ} {V : Matrix X (J × K) ℂ} {M : Matrix A J ℂ}

omit [DecidableEq X] in
theorem PrefixValue.fixes_scalar {b : Prop} {N : Op ((X × X) × (X × X))}
    (s : PrefixValue V b N) (hv : Vᴴ * V = 1) :
    N * scalarSlotCenter V = scalarSlotCenter V := by
  by_cases h : b
  · obtain ⟨n,g,T,e⟩ := s.1 h
    let _ := g
    rw [e]
    exact packet_absorbs_scalar _ T hv _
  rw [s.2 h]
  exact scalarSlotCenter_idempotent _ hv

omit [DecidableEq X] in
theorem PrefixValue.fixes_space {b : Prop} {N : Op ((X × X) × (X × X))}
    (s : PrefixValue V b N) (hv : Vᴴ * V = 1) : N *ᵥ pack (space V) = pack (space V) := by
  have fixed := s.fixes_scalar hv
  have act : scalarSlotCenter V *ᵥ pack (space V) = pack (space V) := by
    rw [scalarSlotCenter,outer,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,pack_trace,
      (space_positive V).isHermitian.eq,projection hv,space_trace _ hv]
    let c : ℂ := Fintype.card (J × J)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    funext i
    change c⁻¹ * (pack (space V) i * c) = _
    rw [mul_comm (pack (space V) i) c,inv_mul_cancel_left₀ hc]
  calc
    _ = N *ᵥ (scalarSlotCenter V *ᵥ pack (space V)) := by rw [act]
    _ = _ := by rw [Matrix.mulVec_mulVec,fixed,act]

theorem reset_expansion {D : Type} [Fintype D] (P Q : Op D) (adj : Qᴴ = Q)
    (sq : Q * Q = Q) (nz : Q.trace ≠ 0) (N : Op (D × D))
    (fixed : N *ᵥ pack Q = pack Q) :
    ∃ c : ℂ,c ≠ 0 ∧ expand (Z P Qᵀ) Nᵀ = c • outer P := by
  let q := pack Q
  let p := pack P
  have form : Z P Qᵀ = Q.trace⁻¹ • Matrix.vecMulVec p q := by
    ext ⟨i,j⟩ ⟨a,b⟩
    rw [Z,Matrix.trace_transpose]
    change P i j * Q a b * Q.trace⁻¹ = Q.trace⁻¹ * (P i j * Q a b)
    rw [mul_comm]
  have tr : q ⬝ᵥ star q = Q.trace := by
    rw [dotProduct_comm]
    exact (pack_trace Q Q).trans (by rw [adj,sq])
  have fixed' : q ᵥ* Nᵀ = q := (Matrix.vecMul_transpose N q).trans fixed
  have inv := inv_ne_zero nz
  refine ⟨Q.trace⁻¹ * (star (Q.trace⁻¹) * Q.trace),mul_ne_zero inv
    (mul_ne_zero (star_ne_zero.mpr inv) nz),?_⟩
  rw [form,expand,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.vecMulVec_mul,fixed',
    Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec,tr]
  ext i j
  change Q.trace⁻¹ * (star Q.trace⁻¹ * (p i * (Q.trace * star (p j)))) =
    Q.trace⁻¹ * (star Q.trace⁻¹ * Q.trace) * (p i * star (p j))
  ring

end Holant.Pauli.Slot.Hilbert
