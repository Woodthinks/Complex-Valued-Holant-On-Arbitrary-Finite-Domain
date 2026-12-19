import Holant.ClassicalFiniteBound
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Determinant-one lifts of bounded projective systems

Closing a collection under multiplication up to scalars suffices.
Determinant-one lifts form an ordinary subgroup whose exponent divides
the product of the projective exponent and the dimension.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

structure System (S : Set (Op X)) (e : ℕ) : Prop where
  one : (1 : Op X) ∈ S
  unit : ∀ A ∈ S, Aᴴ * A = 1
  mul : ∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, ∃ c : ℂ, A * B = c • C
  exponent : ∀ A ∈ S, ∃ c : ℂ, A^e = c • (1 : Op X)

namespace System

variable {S : Set (Op X)} {e : ℕ} (h : System S e)

def lifts (h : System S e) : Submonoid (Rot X) where
  carrier := {U | U.val.det = 1 ∧ ∃ A ∈ S, ∃ c : ℂ, U.val = c • A}
  one_mem' := ⟨Matrix.det_one,1,h.one,1,(one_smul _ _).symm⟩
  mul_mem' := by
    intro U V hu hv
    rcases hu with ⟨u,A,ha,a,ea⟩
    rcases hv with ⟨v,B,hb,b,eb⟩
    obtain ⟨C,hc,c,w⟩ := h.mul A ha B hb
    refine ⟨?_,C,hc,a * (b * c),?_⟩
    · change (U.val * V.val).det = 1
      rw [Matrix.det_mul,u,v,one_mul]
    · change U.val * V.val = _
      rw [ea,eb,Matrix.smul_mul,Matrix.mul_smul,w,smul_smul,smul_smul,mul_assoc]

theorem power {U : Rot X} (hu : U ∈ h.lifts) : U.val^(e * Fintype.card X) = 1 := by
  obtain ⟨u,A,ha,a,ea⟩ := hu
  obtain ⟨c,w⟩ := h.exponent A ha
  have b : U.val^e = (a^e * c) • (1 : Op X) := by
    rw [ea,smul_pow,w,smul_smul]
  have g := congrArg Matrix.det b
  rw [Matrix.det_pow,u,one_pow,Matrix.det_smul,Matrix.det_one,mul_one] at g
  rw [pow_mul,b,smul_pow,one_pow,← g,one_smul]

variable [Nonempty X]

def group (h : System S e) (he : 0 < e) : Subgroup (Rot X) where
  toSubmonoid := h.lifts
  inv_mem' := by
    intro U hu
    have a : U^(e * Fintype.card X) = 1 := Subtype.ext (h.power hu)
    have b : 0 < e * Fintype.card X := Nat.mul_pos he Fintype.card_pos
    have w : U⁻¹ = U^(e * Fintype.card X-1) := by
      apply mul_right_cancel (b := U)
      rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel b,a]
    rw [w]
    exact h.lifts.pow_mem hu _

theorem normalized (A : Op X) (ha : Aᴴ * A = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ star c * c = 1 ∧ (c • A).det = 1 := by
  have hp := Fintype.card_pos (α := X)
  have hu : IsUnit A := isUnit_of_mul_isUnit_right (ha.symm ▸ isUnit_one : IsUnit (Aᴴ * A))
  have hn := ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ hp
  have nz : c ≠ 0 := fun h0 => by
    rw [h0,zero_pow hp.ne'] at hc
    exact (inv_ne_zero hn) hc.symm
  have d : (c • A).det = 1 := by rw [Matrix.det_smul,hc,inv_mul_cancel₀ hn]
  have u : ((c • A)ᴴ * (c • A)).det = 1 := by
    rw [Matrix.det_mul,Matrix.det_conjTranspose,d,star_one,one_mul]
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,ha,smul_smul,
    Matrix.det_smul,Matrix.det_one,mul_one] at u
  have v : Complex.normSq c ^ Fintype.card X = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self]
    exact u
  have uu := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg c) hp.ne').mp v
  refine ⟨c,nz,?_,d⟩
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,uu,Complex.ofReal_one]

end System

end FiniteForm

end Holant.Pauli

