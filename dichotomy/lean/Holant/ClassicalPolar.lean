import Holant.ClassicalPositive
import Holant.Cone

/-!
# A polarized polynomial test on ordinary classical matrices

For two independent ordinary tables form the cross Gram matrix. An
overlap of rows forces a bounded power identity on each minor. After
multiplying by the four corners this is a polynomial identity in one
table with the other held fixed. Transposition and conjugation exchange
the tables. We can therefore pass one argument at a time to the algebraic
closure and use positivity only on the final diagonal.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

namespace Polar

open Interpolation

variable {X Z U : Type} [Fintype X] [Fintype Z] (j : X → Z → U)

def cross (f g : U → ℂ) (x y : X) : ℂ :=
  gram (fun z => f (j x z)) (fun z => g (j y z))

def obstruction {R : Type} [CommRing R] (m : ℕ) (a b c d : R) :=
  a * d * (b * c) * ((a * d) ^ m - (c * b) ^ m)

def Compares (M : X → X → ℂ) : Prop :=
  ∀ x y, obstruction (Fintype.card X).factorial (M x x) (M x y) (M y x) (M y y) = 0

theorem powered_compares {M : X → X → ℂ} (h : Powered M) : Compares M := by
  intro x y
  by_cases ha : M x x = 0
  · simp [obstruction,ha]
  by_cases hc : M y x = 0
  · simp [obstruction,hc]
  obtain ⟨m,hm,hle,he⟩ := powered_rows h (x := x) (y := y) ⟨x,ha,hc⟩
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hm hle
  rw [obstruction,hk,pow_mul,pow_mul,he x y,sub_self,mul_zero]

theorem Compares.scale {M : X → X → ℂ} (h : Compares M) (u : ℂ) :
    Compares (fun x y => u * M x y) := by
  intro x y
  have hh := h x y
  unfold obstruction at hh ⊢
  rw [mul_mul_mul_comm u _ u,mul_mul_mul_comm u _ u (M y x),
    mul_mul_mul_comm u _ u (M x y),mul_pow,mul_pow (u*u) (M y x * M x y),← mul_sub]
  rw [mul_mul_mul_comm (u*u),mul_mul_mul_comm ((u*u)*(u*u)),hh,mul_zero]

omit [Fintype X] in
theorem flip (f g : U → ℂ) (x y : X) :
    star (cross j f g x y) = cross j g f y x := Gram.conjugate _ _

theorem swap {f g : U → ℂ} (h : Compares (cross j f g)) : Compares (cross j g f) := by
  intro x y
  have hh := congrArg star (h x y)
  simp only [obstruction,star_mul',star_sub,star_pow,flip,star_zero] at hh
  rw [mul_comm (cross j g f y x) (cross j g f x y)] at hh
  unfold obstruction
  rw [mul_comm (cross j g f y x) (cross j g f x y)]
  exact hh

omit [Fintype X] in
theorem scaled (f g : U → ℂ) (a b : ℂ) :
    cross j (a • f) (b • g) = fun x y => b * star a * cross j f g x y := by
  funext x y
  unfold cross gram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Pi.smul_apply,smul_eq_mul,star_mul']
  ac_rfl

open MvPolynomial in
def polynomial (f : U → ℂ) (x y : X) : MvPolynomial U ℂ :=
  ∑ z, MvPolynomial.X (j y z) * C (star (f (j x z)))

omit [Fintype X] in
theorem polynomial_eval (f g : U → ℂ) (x y : X) :
    MvPolynomial.eval g (polynomial j f x y) = cross j f g x y := by
  simp only [polynomial,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,cross,gram]

theorem transfer {S : Set (U → ℂ)} {f g : U → ℂ}
    (h : ∀ t ∈ S, Compares (cross j f t)) (hg : g ∈ hull S) :
    Compares (cross j f g) := by
  intro x y
  let P := obstruction (Fintype.card X).factorial
    (polynomial j f x x) (polynomial j f x y) (polynomial j f y x) (polynomial j f y y)
  have he (w : U → ℂ) : MvPolynomial.eval w P =
      obstruction (Fintype.card X).factorial (cross j f w x x) (cross j f w x y)
        (cross j f w y x) (cross j f w y y) := by
    simp only [P,obstruction,map_mul,map_pow,map_sub,polynomial_eval]
  rw [← he]
  exact hg P fun t ht => (he t).trans (h t ht x y)

theorem closure {S : Set (U → ℂ)}
    (h : ∀ f ∈ S, ∀ g ∈ S, Powered (cross j f g))
    {f g : U → ℂ} (hf : f ∈ cone S) (hg : g ∈ cone S) : Compares (cross j f g) := by
  refine transfer j ?_ hg
  rintro _ ⟨b,v,hv,rfl⟩
  apply swap j
  refine transfer j ?_ hf
  rintro _ ⟨a,u,hu,rfl⟩
  rw [scaled]
  exact (powered_compares (h v hv u hu)).scale _

theorem Compares.split {f : X → Z → ℂ} (h : Compares (fun x y => gram (f x) (f y)))
    (x y : X) : Proportional (f x) (f y) ∨ gram (f x) (f y) = 0 := by
  by_cases hs : gram (f x) (f y) = 0
  · exact Or.inr hs
  have hl : Live (f x) := by
    by_contra! hn
    unfold Live at hn
    push Not at hn
    exact hs (by simp [gram,hn])
  have hr : Live (f y) := by
    by_contra! hn
    unfold Live at hn
    push Not at hn
    exact hs (by simp [gram,hn])
  have hv : gram (f y) (f x) ≠ 0 := by rw [← Gram.conjugate]; exact star_ne_zero.mpr hs
  have h0 := mul_ne_zero (mul_ne_zero (gram_self_ne hl) (gram_self_ne hr)) (mul_ne_zero hs hv)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp (h x y)).resolve_left h0)
  have hq := congrArg Complex.normSq he
  rw [map_pow,map_pow] at hq
  apply Or.inl
  apply Gram.proportional hl hs
  apply Gram.determinant
  rw [← Complex.normSq_mul,← Complex.normSq_mul]
  exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    (Nat.factorial_pos (Fintype.card X)).ne').mp hq

/-- No metric closure hypothesis is used for ordinary classical tables. -/
theorem split_cone {S : Set (U → ℂ)}
    (h : ∀ f ∈ S, ∀ g ∈ S, Powered (cross j f g))
    {w : U → ℂ} (hw : w ∈ cone S) (x y : X) :
    Proportional (fun z => w (j x z)) (fun z => w (j y z)) ∨ cross j w w x y = 0 :=
  Compares.split (f := fun u z => w (j u z)) (closure j h hw hw) x y

end Polar

end Holant.ClassicalSum

