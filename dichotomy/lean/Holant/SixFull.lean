import Holant.SixLimit
import Holant.SixBend

/-! The coincident-frame limit has full input and output marginals. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}



theorem marked_gram [Fintype X] [Fintype Y] (A : Matrix Y X ℂ)
    (u : X → Y) (hp : ∀ x, A (u x) x ≠ 0)
    (hz : ∀ x j, j ≠ x → A (u x) j = 0) : (Aᴴ * A).PosDef := by
  have hi : Function.Injective A.mulVec := by
    intro x y he
    funext i
    have hs (v : X → ℂ) : (A *ᵥ v) (u i) = A (u i) i * v i := by
      rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
      · intro j _ hj
        exact mul_eq_zero_of_left (hz i j hj) _
      simp
    exact mul_left_cancel₀ (hp i) (by rw [← hs,← hs,he])
  simpa using (Matrix.PosDef.one (n := Y) (R := ℂ)).conjTranspose_mul_mul_same hi

variable (e : ∀ i, Fin (b i))
include e

theorem first_gram :
    let F := flat (joined (1 : Op (Arms a b)))
    (Fᴴ * F).PosDef := by
  apply marked_gram _ (fun x => (x,x,x))
  · intro x
    have hh : (b x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (e x.1)).ne'
    simp [flat,at_one,hh]
  intro x y h
  simp [flat,at_one,h]

theorem second_gram :
    let F := flat (joined (1 : Op (Arms a b)))
    (left (F * Fᴴ)).PosDef := by
  let F := flat (joined (1 : Op (Arms a b)))
  let A : Matrix ((Arms a b × Arms a b) × Arms a b) (Arms a b) ℂ :=
    Matrix.of fun i j => star (F (j,i.1) i.2)
  have he : left (F * Fᴴ) = Aᴴ * A := by
    ext x y
    simp [A,left,Matrix.mul_apply,Fintype.sum_prod_type]
  change (left (F * Fᴴ)).PosDef
  rw [he]
  apply marked_gram _ (fun x => ((x,x),x))
  · intro x
    have hh : (b x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (e x.1)).ne'
    simp [A,F,flat,at_one,hh]
  intro x y h
  simp [A,F,flat,at_one,Ne.symm h]

end Holant.Six
