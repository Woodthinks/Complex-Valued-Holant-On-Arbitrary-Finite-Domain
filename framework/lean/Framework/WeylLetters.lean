import Framework.ChargeTest
import Framework.Regular
import Framework.TwinLanguage

/-! The Weyl change of basis on a doubled wire. We use unnormalized
columns; each contraction with the opposite letter has value q. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Weyl
open Matrix CapBasis
open scoped ComplexConjugate
variable {D : Type} [Field D] [Fintype D] [DecidableEq D] {ψ : AddChar D ℂ}
variable (h : ψ.IsPrimitive)

def mate (i : D × D) := (i.1,-i.2)

theorem gram (i j : D × D) :
    ((system h).synthᵀ*(system h).synth) i j =
      if j=mate i then (Fintype.card D : ℂ) else 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,e⟩ := j
  have k := cap ψ h a b c e
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply] at k
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  have g : a=c ∧ b= -e ↔ (c,e)=mate (a,b) := by
    simp only [mate,Prod.mk.injEq]
    rw [eq_comm (a:=a),← neg_eq_iff_eq_neg,eq_comm (a:=-b)]
  simp only [g] at k
  exact k

def systemLetters : Letters (D × D) (D × D) where
  U := (system h).synth
  τ := mate
  inv := fun x => by simp [mate]
  size := rfl
  rule := fun i j => by
    rw [gram]
    have n : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases t : j=mate i <;> simp [t,n]

theorem scale (i : D × D) : (systemLetters h).w i=Fintype.card D := by
  change ((system h).synthᵀ*(system h).synth) _ _=_
  rw [gram,ite_eq_left]
  exact ((systemLetters h).inv i).symm

theorem dual : (systemLetters h).V=(system h).analysis := by
  ext i j
  rw [Letters.V,Matrix.of_apply,scale]
  rfl

theorem swap_factor (u v : D × D) :
    W ψ u.1 u.2 * W ψ v.1 v.2 =
      ψ (u.2*v.1 - v.2*u.1) • (W ψ v.1 v.2 * W ψ u.1 u.2) := by
  rw [product,product,smul_smul,← ψ.map_add_eq_mul,sub_add_cancel,
    add_comm u.1 v.1,add_comm u.2 v.2]

omit [Field D] [DecidableEq D] in
theorem sharp_entry (M X : Matrix D D ℂ) (i j : D) :
    (∑ p : D × D, sharp M (i,j) p * X p.1 p.2) = (M*X*Mᴴ) i j := by
  rw [Fintype.sum_prod_type,Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [sharp,kronecker_apply,Matrix.map_apply,conjTranspose_apply]
  change M i a * conj (M j b) * X a b=M i a * (X a b * conj (M j b))
  ring

theorem eigen (u : D × D) :
    sharp ((system h).L u)*(systemLetters h).U =
      (systemLetters h).U*diagonal (fun v : D × D => ψ (u.2*v.1-v.2*u.1)) := by
  ext ⟨a,b⟩ v
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  change (∑ p, sharp ((system h).L u) (a,b) p * (system h).L v p.1 p.2) = _
  rw [sharp_entry]
  change (W ψ u.1 u.2 * W ψ v.1 v.2 * (W ψ u.1 u.2)ᴴ) a b=_
  rw [swap_factor u v,Matrix.smul_mul,Matrix.mul_assoc,unitary,Matrix.mul_one,
    Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Holant.Framework.Weyl
