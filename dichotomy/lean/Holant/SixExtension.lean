import Holant.SixInteraction
import Holant.Regular
import Holant.ChannelInteraction

/-! Extend the mixed identity in the ket and then in the bra.
Complex conjugation is needed only to interchange their roles. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]

open Interpolation

def Extends (U : Set (Op X)) (M : Op X) := pack M ∈ hull (pack '' U)

omit [Fintype X] in
theorem extends_transfer {U : Set (Op X)} {M : Op X} (hm : Extends U M)
    {f g : Op X → ℂ}
    (hf : Regular (fun v => f (pack.symm v))) (hg : Regular (fun v => g (pack.symm v)))
    (h : ∀ N ∈ U, f N = g N) : f M = g M := by
  have hh := (hf.sub hg).transfer hm
  simp only [LinearEquiv.symm_apply_apply,sub_eq_zero] at hh
  apply hh
  rintro _ ⟨N,hn,rfl⟩
  simpa using h N hn

theorem pass_adj {M : Op (X × Y)} (hm : Passes M) : Passes Mᴴ := by
  rw [passes_iff] at *
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Mixing.left_star,Mixing.right_star,Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hm.symm

theorem polarized_extend {U : Set (Op (X × Y))} {G M : Op (X × Y)}
    (hm : Extends U M) (h : ∀ A ∈ U, Passes (A * G)) : Passes (M * G) := by
  intro x y i j
  refine extends_transfer hm
    (f := fun A => ∑ u, ∑ v, left (A * G) x u * (A * G) (u,y) (i,v) * right (A * G) v j)
    (g := fun A => ∑ u, ∑ v, right (A * G) y v * (A * G) (x,v) (u,j) * left (A * G) u i)
    ?_ ?_ (fun A ha => h A ha x y i j)
  all_goals
    simp only [left,right,Matrix.of_apply,Matrix.mul_apply]
    repeat' first | (apply Regular.sum; intro) | apply Regular.mul
    all_goals first | apply Regular.const | exact Regular.var (_,_)

theorem mixed_extend {U : Set (Op (X × Y))} {M N : Op (X × Y)}
    (hm : Extends U M) (hn : Extends U N)
    (h : ∀ A ∈ U, ∀ B ∈ U, Passes (A * Bᴴ)) : Passes (M * Nᴴ) := by
  apply polarized_extend hm
  intro A ha
  have ht := polarized_extend (G := Aᴴ) hn (fun B hb => h B hb A ha)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using pass_adj ht

end Holant.Six
