import Holant.MachineEigenlines

/-!
# Passing an eigenline test to a tensor factor

A normalized dual on the unsplit tensor induces a dual on the
registered factor by evaluating it against the complementary tensor.
This works over any field, with no choice of square root or conjugation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Residual
open Matrix
variable {A B C k : Type} [Field k] [Fintype A] [Fintype B] [Fintype C]
  (e : A ≃ B × C) (t : C → k) (u : A → k)

def expand (g : B → k) : A → k := fun a => g (e a).1 * t (e a).2
def dual (b : B) : k := ∑ c, u (e.symm (b,c)) * t c

theorem evaluation (g : B → k) : dual e t u ⬝ᵥ g = u ⬝ᵥ expand e t g := by
  simp only [dual,dotProduct,Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e.symm _ _ (fun z => by
    simp only [expand,Equiv.apply_symm_apply]
    ac_rfl)

variable [DecidableEq C]

def localOp (M : Matrix B B k) : Matrix A A k :=
  Matrix.of fun a b => M (e a).1 (e b).1 * if (e a).2 = (e b).2 then 1 else 0

theorem action (g : B → k) (M : Matrix B B k) :
    localOp e M *ᵥ expand e t g = expand e t (M *ᵥ g) := by
  funext a
  simp only [Matrix.mulVec,dotProduct,localOp,Matrix.of_apply,expand]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp [mul_assoc]

omit [DecidableEq C] [Fintype B] [Fintype C] in
theorem live (g : B → k) (h : u ⬝ᵥ expand e t g = 1) : ∃ c, t c ≠ 0 := by
  by_contra! n
  simp [expand,n,dotProduct] at h

theorem follows (g : B → k) (M : Matrix B B k)
    (h : u ⬝ᵥ expand e t g = 1) (s : Follows (expand e t g) u (localOp e M)) :
    Follows g (dual e t u) M := by
  unfold Follows at s
  rw [action,← evaluation] at s
  intro nz
  obtain ⟨c,hc⟩ := live e t u g h
  funext b
  have v := congrFun (s nz) (e.symm (b,c))
  simp only [expand,Equiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc] at v
  exact mul_right_cancel₀ hc v

end Holant.Quadratic.Residual
