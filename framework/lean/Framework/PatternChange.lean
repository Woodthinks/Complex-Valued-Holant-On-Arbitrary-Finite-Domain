import Framework.FourBonds

/-! Independent changes of coordinates on different positions preserve the full support of nonzero sign patterns. This also covers nullary tensors. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Structure

variable {D L U : Type} [Fintype D] [Fintype L] {n : ℕ}

theorem composite (f : Tensor D n) (R : Fin n → Matrix D L ℂ) (S : Fin n → Matrix L U ℂ) :
    localize (localize f R) S=localize f (fun i => R i*S i) := by
  funext y
  unfold localize
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc,Finset.prod_mul_distrib]

theorem vanish [DecidableEq L] (f : Tensor D n) (R : Fin n → Matrix D L ℂ)
    (S : Fin n → Matrix L L ℂ) (u : ∀ i, IsUnit (S i)) :
    localize f (fun i => R i*S i)=0 ↔ localize f R=0 := by
  classical
  rw [← composite]
  constructor
  · intro h
    have a := congrArg (fun g => localize g (fun i => (S i)⁻¹)) h
    have e : (fun i => S i*(S i)⁻¹)=fun _ => 1 := by
      funext i;exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (u i))
    rw [composite,e,composite] at a
    have w : localize (0 : Tensor L n) (fun i => (S i)⁻¹)=0 := by ext; simp [localize]
    simpa only [Matrix.mul_one] using a.trans w
  intro h
  rw [h]
  ext; simp [localize]

theorem paired [DecidableEq L] (f : Tensor D n) (X Y : Matrix D L ℂ)
    (R : Matrix L L ℂ) (h : IsUnit R) (p : Fin n → Bool) :
    localize f (letter (X*R) (Y*R⁻¹ᵀ) ∘ p)=0 ↔ localize f (letter X Y ∘ p)=0 := by
  have u : IsUnit R⁻¹ᵀ := (Matrix.isUnit_transpose _).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_nonsing_inv_det _ ((Matrix.isUnit_iff_isUnit_det _).mp h)))
  have eq : letter (X*R) (Y*R⁻¹ᵀ) ∘ p=fun i => (letter X Y ∘ p) i * letter R R⁻¹ᵀ (p i) := by
    funext i;cases a : p i <;> simp [a,letter]
  rw [eq]
  apply vanish
  intro i;cases a : p i
  · exact h
  exact u

end Holant.Framework.Incidence
