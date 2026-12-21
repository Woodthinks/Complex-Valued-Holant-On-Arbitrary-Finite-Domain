import Framework.Letters

/-! Local coordinate changes preserve every fixed-cut factorization. The proof swaps the summation variables on one side of the cut and uses the same minor identity as on the original tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Letters
open Structure

variable {D I : Type} [Fintype D] [Fintype I] (S : Letters D I) {n : ℕ}

def exchange (s : Finset (Fin n)) : (Fin n → D) × (Fin n → D) ≃ (Fin n → D) × (Fin n → D) :=
  Function.Involutive.toPerm (fun p => (mix s p.1 p.2,mix s p.2 p.1)) (by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [mix,h])

def transform (f : Tensor D n) : Tensor I n := fun x => S.read x f

theorem split_transfer {f : Tensor D n} {s : Finset (Fin n)} (h : Splits f s) :
    Splits (S.transform f) s := by
  rw [splits_iff_minors] at *
  intro x y
  unfold transform
  rw [read_apply,read_apply,read_apply,read_apply,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (exchange s)
  rintro ⟨a,b⟩
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ j, S.V (mix s x y j) _),h a b]
  apply congrArg₂ (· * ·) _ rfl
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [show exchange s (a,b)=(mix s a b,mix s b a) from rfl]
  by_cases hi : i ∈ s <;> simp [mix,hi,mul_comm]

theorem indecomposable_of_transform {f : Tensor D n} (h : Indecomposable (S.transform f)) :
    Indecomposable f := by
  refine ⟨fun e => h.1 (by ext; simp [transform,e]),?_⟩
  exact fun s a b u => h.2 s a b (S.split_transfer u)

end Holant.Framework.Letters
