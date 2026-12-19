import Holant.ChannelFlagCoordinate

/-!
# A common scalar shift on every physical block

Bounds on the represented matrix units recover the heights of an
embedded block, up to one additive constant. The constant is read
from any pair of nonzero inverse entries at the same coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

variable {A : Matrix X Y K} {B : Matrix Y X K}

omit [Fintype X] [DecidableEq X] in
theorem entry_nz {i j : X} {a b : Y} (h : A i a ≠ 0) (k : B b j ≠ 0) :
    (A * Matrix.single a b (1 : K) * B) i j ≠ 0 := by
  simp [Matrix.mul_apply,Matrix.single,ite_and,h,k]

omit [DecidableEq X] in
theorem translated [Nonempty Y] (idn : B * A = 1)
    (h : ∀ a b, Bound u u (v a - v b) (A * Matrix.single a b (1 : K) * B)) :
    ∃ c, Down (fun j => v j+c) u A ∧ Down u (fun j => v j+c) B := by
  obtain ⟨a⟩ := ‹Nonempty Y›
  have he : (B * A) a a ≠ 0 := by rw [idn,one_apply_eq]; exact one_ne_zero
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨u i - v a,fun j b hj => ?_,fun b j hj => ?_⟩
  · have h₁ := h b a j i (entry_nz hj (left_ne_zero_of_mul hi))
    linarith
  · have h₁ := h a b i j (entry_nz (right_ne_zero_of_mul hi) hj)
    linarith

def extend (e : Y ↪ X) (M : Matrix Y Y K) := inc K e * M * (inc K e)ᵀ

theorem extend_mul (e : Y ↪ X) (M N : Matrix Y Y K) :
    extend e (M*N) = extend e M * extend e N := by
  rw [extend,extend,extend,Matrix.mul_assoc _ (inc K e)ᵀ,← Matrix.mul_assoc (inc K e)ᵀ,
    ← Matrix.mul_assoc (inc K e)ᵀ,inc_left,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem shifted [Nonempty Y] (e : Y ↪ X) (g : (Matrix X X K)ˣ) (q : (Matrix Y Y K)ˣ)
    (h : ∀ a b, Bound u u (v a - v b)
      (conj g (extend e (conj q⁻¹ (Matrix.single a b (1 : K)))))) :
    ∃ c, Down (fun j => v j+c) u (g.val * inc K e * q.inv) ∧
      Down u (fun j => v j+c) (q.val * (inc K e)ᵀ * g.inv) := by
  apply translated
  · rw [Matrix.mul_assoc _ g.inv,← Matrix.mul_assoc g.inv,
      ← Matrix.mul_assoc g.inv,g.inv_val,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inc K e)ᵀ,inc_left,Matrix.one_mul,q.val_inv]
  · intro a b
    simpa [conj,extend,Matrix.mul_assoc] using h a b


end Controlled
end Holant.Channel.Filtration