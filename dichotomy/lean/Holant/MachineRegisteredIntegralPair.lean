import Holant.MachineWeylPresentation
import Holant.MachineRegisteredFixedDescent
import Holant.MachineRelayCut
import Holant.DescentPlace

/-! A projector integral at the chosen place has two reciprocal
integral representatives. A unit diagonal entry of its unnormalized
outer product supplies the pivot. This works with arbitrary phases
of the underlying projective packet. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {X K : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Field K]
  {M N : Matrix X X ℂ} {Q : Relay.Label X ℂ}

omit [Nonempty X] in
theorem Pair.inner (h : Pair Q M N (Fintype.card X : ℂ)⁻¹) :
    flat N ⬝ᵥ flat M = Fintype.card X := by
  rw [← show Matrix.trace (1 : Matrix X X ℂ) = (Fintype.card X : ℂ) from Matrix.trace_one,← h.inverse]
  simp only [dotProduct,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply,flat]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem Pair.fixed (h : Pair Q M N (Fintype.card X : ℂ)⁻¹) :
    Q *ᵥ flat M = flat M := by
  have nz : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [h.rep,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,h.inner]
  ext i
  change (Fintype.card X : ℂ)⁻¹ * (flat M i * (Fintype.card X : ℂ)) = _
  rw [mul_left_comm,inv_mul_cancel₀ nz,mul_one]

variable (ν : Descent.Place K)

structure IntegralPair (M N : Matrix X X ℂ) (P : Relay.Label X K) where
  first : Matrix X X ν.A
  last : Matrix X X ν.A
  phase : ℂˣ
  up : first.map ν.A.subtype = (phase : ℂ) • M
  down : last.map ν.A.subtype = ((phase : ℂ)⁻¹) • N
  inverse : firstᵀ * last = 1
  fixed : P *ᵥ flat (first.map ν.reduce) = flat (first.map ν.reduce)

omit [Nonempty X] in
theorem IntegralPair.reduce_inverse {P : Relay.Label X K} (h : IntegralPair ν M N P) :
    (h.first.map ν.reduce)ᵀ * h.last.map ν.reduce = 1 := by
  change h.firstᵀ.map ν.reduce * h.last.map ν.reduce = 1
  rw [← Matrix.map_mul,h.inverse,Matrix.map_one] <;> simp

private theorem unit_pivot (A : Relay.Label X ν.A)
    (eq : ∀ x y,ν.A.subtype (A x y) = flat M x * flat N y)
    (inverse : Mᵀ * N = 1) : ∃ i : X × X,IsUnit (A i i) := by
  let y : X := Classical.arbitrary X
  have one : ∑ x,A (x,y) (x,y) = 1 := by
    apply ν.A.subtype_injective
    rw [map_sum,map_one]
    have atEntry := congrFun (congrFun inverse y) y
    simpa only [eq,flat,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using atEntry
  have existsUnit : ∃ x,ν.reduce (A (x,y) (x,y)) ≠ 0 := by
    by_contra! vanish
    have bad := congrArg ν.reduce one
    simp only [map_sum,vanish,Finset.sum_const_zero,map_one] at bad
    exact zero_ne_one bad
  obtain ⟨x,live⟩ := existsUnit
  refine ⟨(x,y),?_⟩
  rw [ν.A.valuation_eq_one_iff]
  exact (ν.unit_iff _).mp live

theorem Pair.integral {P : Relay.Label X K} (h : Pair Q M N (Fintype.card X : ℂ)⁻¹)
    (read : Relay.Source ν.A.subtype ν.reduce (RingHom.id K) Q P) :
    Nonempty (IntegralPair ν M N P) := by
  obtain ⟨B,top,low⟩ := read
  let A : Relay.Label X ν.A := (Fintype.card X : ν.A) • B
  have size : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have eq (x y : X × X) : ν.A.subtype (A x y) = flat M x * flat N y := by
    have entry := congrFun (congrFun (top.trans h.rep) x) y
    change ν.A.subtype (B x y) = (Fintype.card X : ℂ)⁻¹ * (flat M x * flat N y) at entry
    change ν.A.subtype ((Fintype.card X : ν.A) * B x y) = _
    rw [map_mul,map_natCast,entry,mul_inv_cancel_left₀ size]
  obtain ⟨i,u⟩ := unit_pivot ν A eq h.inverse
  have pair : ν.A.subtype u.unit.val = flat M i * flat N i := eq _ _
  have nz : flat M i * flat N i ≠ 0 :=
    pair ▸ (Units.map ν.A.subtype.toMonoidHom u.unit).ne_zero
  let a := Units.mk0 (flat N i) (right_ne_zero_of_mul nz)
  let F : Matrix X X ν.A := of fun x y => A (x,y) i
  let G : Matrix X X ν.A := of fun x y => u.unit.inv * A i (x,y)
  have up : F.map ν.A.subtype = (a : ℂ) • M := by
    refine Matrix.ext fun x y => ?_
    exact (eq (x,y) i).trans (mul_comm _ _)
  have down : G.map ν.A.subtype = (a : ℂ)⁻¹ • N := by
    have inv : ν.A.subtype u.unit.inv * (flat M i * flat N i) = 1 := by
      rw [← pair,← map_mul,u.unit.inv_val,map_one]
    have sub : ν.A.subtype u.unit.inv * flat M i = (flat N i)⁻¹ :=
      eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).trans inv)
    ext x y
    change ν.A.subtype (u.unit.inv * A i (x,y)) = (flat N i)⁻¹ * N x y
    rw [map_mul,eq,← mul_assoc,sub]
    rfl
  refine ⟨⟨F,G,a,up,down,?_,?_⟩⟩
  · have inv : (F.map ν.A.subtype)ᵀ * G.map ν.A.subtype = 1 := by
      rw [up,down,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_inv_cancel₀ a.ne_zero,one_smul,h.inverse]
    refine Matrix.ext fun x y => ?_
    apply ν.A.subtype_injective
    have entry := congrFun (congrFun inv x) y
    simpa [Matrix.mul_apply,Matrix.one_apply,apply_ite] using entry
  · have eqP : B.map ν.reduce = P := low
    rw [← eqP]
    refine fixed_specialize ν.A.subtype ν.A.subtype_injective ν.reduce B F ?_
    rw [top,up]
    exact flat_scale M _ (a : ℂ) Q h.fixed rfl

end Holant.Oracle.Chart.Weyl
