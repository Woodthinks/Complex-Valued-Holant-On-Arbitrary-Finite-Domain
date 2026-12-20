import Holant.ManyExpansion

/-! A cut separates the edge colours into two sets. The ordering within
each set and the ordering on the original instance may be unrelated. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many

variable {C A B D : Type}

def cutTensor (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D) : Op C D :=
  Matrix.of fun x y => U (fun a => x (e.symm (.inl a))) (fun a => y (e.symm (.inl a))) *
    V (fun b => x (e.symm (.inr b))) (fun b => y (e.symm (.inr b)))

theorem cutTensor_swap (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D) :
    cutTensor e U V = cutTensor (e.trans (Equiv.sumComm A B)) V U := by
  ext x y
  exact mul_comm _ _

theorem cutTensor_live (e : C ≃ A ⊕ B) {U : Op A D} {V : Op B D}
    (h : cutTensor e U V ≠ 0) : U ≠ 0 ∧ V ≠ 0 := by
  constructor
  · rintro rfl
    exact h (Matrix.ext fun _ _ => zero_mul _)
  · rintro rfl
    exact h (Matrix.ext fun _ _ => mul_zero _)

end Holant.Many
