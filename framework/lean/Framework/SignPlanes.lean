import Framework.Phase
import Framework.MinorChange

/-! A pair of isotropic letters on each data plane, completed by fixed coordinate vectors on unused states. In the bilinear pairing the two signs exchange and all remaining letters are self-dual. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Matrix Realification

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]

abbrev Index (D R : Type) := D × Bool ⊕ R

def flip : Index D R → Index D R
  | .inl (x,b) => .inl (x,!b)
  | .inr i => .inr i

def block : Index D R → Index D R → ℂ
  | .inl (x,b),.inl (y,c) => if x=y then v c b else 0
  | .inr i,.inr j => if i=j then 1 else 0
  | _,_ => 0

theorem bit (a b : Bool) :
    (∑ x : Bool, v a x*v b x)=if b=(!a) then 1 else 0 := by
  cases a <;> cases b <;> simp [Wire.v_mul,Complex.I_mul_I] <;> ring

variable (e : Index D R ≃ Q)

def matrix := Matrix.of fun i j => block (e.symm i) j

theorem pairing (a b : Index D R) :
    ((matrix e)ᵀ*matrix e) a b=if b=flip a then 1 else 0 := by
  rw [Matrix.mul_apply,← e.sum_comp]
  simp only [Matrix.transpose_apply,matrix,Matrix.of_apply,Equiv.symm_apply_apply]
  rcases a with ⟨x,c⟩ | i <;> rcases b with ⟨y,d⟩|j
  · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    by_cases h : x=y
    · subst y
      simpa [block,flip,ite_mul,mul_ite] using bit c d
    simp [block,flip,ite_mul,mul_ite,Ne.symm h]
  · simp [Fintype.sum_sum_type,block,flip]
  · simp [Fintype.sum_sum_type,block,flip]
  simp [Fintype.sum_sum_type,block,flip,mul_ite,eq_comm]

def basis : Letters Q (Index D R) where
  U := matrix e
  τ := flip
  size := (Fintype.card_congr e).symm
  inv := by rintro (⟨x,b⟩|i); · simp [flip]
            rfl
  rule := by intro i j;rw [pairing];split <;> simp_all

end Holant.Framework.SignLayer
