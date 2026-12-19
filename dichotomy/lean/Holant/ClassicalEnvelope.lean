import Holant.ClassicalTyped
import Holant.Cone
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Closure of the ordinary table operations

For every tuple of classical labels take the scalar-saturated Zariski
closure of its ordinary tables. Wiring, multiplication and summation
are polynomial. Complex conjugation is handled by conjugating the
coefficients of each vanishing equation. Every multiplicative
specialization of positive powers stays in this family.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Interpolation
open MvPolynomial

namespace Envelope

variable {U V : Type} {S : Set (U → ℂ)} {T : Set (V → ℂ)} {u : U → ℂ}

/-- A polynomial substitution into a closed target. -/
theorem substitution (F : (U → ℂ) → V → ℂ) (Q : V → MvPolynomial U ℂ)
    (hq : ∀ x v, eval x (Q v) = F x v) (h : ∀ x ∈ S, F x ∈ hull T)
    (hu : u ∈ hull S) : F u ∈ hull T := by
  intro p hp
  have he (x : U → ℂ) : eval x (bind₁ Q p) = eval (F x) p := by
    have e : eval x (bind₁ Q p) = eval (fun i => eval x (Q i)) p := aeval_bind₁ x Q p
    simpa only [hq] using e
  rw [← he]
  exact hu _ fun x hx => (he x).trans (h x hx p hp)

theorem substitute (F : (U → ℂ) → V → ℂ) (Q : V → MvPolynomial U ℂ)
    (hq : ∀ x v, eval x (Q v) = F x v) (hs : ∀ a x, F (a • x) = (a : ℂ) • F x)
    (h : ∀ x ∈ S, F x ∈ cone T) (hu : u ∈ cone S) : F u ∈ cone T := by
  refine substitution (S := scaling S) (T := scaling T) F Q hq ?_ hu
  rintro _ ⟨a,x,hx,rfl⟩
  rw [hs]
  refine substitution (S := scaling T) (T := scaling T) (fun y => a • y)
    (fun i => C a * X i) (fun _ _ => by simp) ?_ (h x hx)
  rintro _ ⟨b,u,hu,rfl⟩
  exact subset_hull _ ⟨a*b,u,hu,mul_smul a b u⟩

theorem multiplied {v : U → ℂ} (h : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hu : u ∈ cone S) (hv : v ∈ cone S) : u * v ∈ cone S := by
  refine substitute (fun x => x * v) (fun i => X i * C (v i))
    (fun _ _ => by simp) (fun _ _ => by simp) ?_ hu
  intro x hx
  refine substitute (x * ·) (fun i => C (x i) * X i)
    (fun _ _ => by simp) (fun _ _ => by simp) ?_ hv
  exact fun y hy => subset_cone _ (h x hx y hy)

theorem conjugate_equation (p : MvPolynomial U ℂ) :
    ∃ q : MvPolynomial U ℂ, ∀ x, eval x q = star (eval (star x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (star a),by simp⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'+q',fun x => by rw [map_add,map_add,star_add,hp',hq']⟩
  | mul_X p i hp =>
    obtain ⟨q,hq⟩ := hp
    exact ⟨q * X i,fun x => by simp only [map_mul,eval_X,hq,star_mul',Pi.star_apply,star_star]⟩

theorem conjugated (h : ∀ f ∈ S, star f ∈ S) (hu : u ∈ cone S) :
    star u ∈ cone S := by
  intro p hp
  obtain ⟨q,hq⟩ := conjugate_equation p
  have hh : eval u q = 0 := by
    apply hu
    rintro _ ⟨a,x,hx,rfl⟩
    rw [hq,hp _ ⟨star a,star x,h x hx,(star_smul _ _).symm⟩,star_zero]
  rw [hq] at hh
  exact star_eq_zero.mp hh

end Envelope

namespace Tables

attribute [local instance] tupleSort

variable {I J σ : Type} {D : σ → Type} [∀ t, Fintype (D t)] (T : Tables ℂ D)

def envelope : Tables ℂ D where
  has s f := f ∈ cone {g | T.has s g}
  one s := subset_cone _ (T.one s)
  mul hf hg := Envelope.multiplied (fun _ h _ k => T.mul h k) hf hg
  pull := by
    intro I J _ _ t k f hf
    let w : Tuple D t → Tuple D (t ∘ k) := fun x i => x (k i)
    exact Envelope.substitute (fun g => g ∘ w) (fun x => X (w x))
      (fun _ _ => eval_X _) (fun _ _ => rfl)
      (fun _ h => subset_cone _ (T.pull t k h)) hf
  sum := by
    intro I _ _ s f hf i
    let F (g : Tuple D s → ℂ) (x : Tuple D s) := ∑ z, g (Function.update x i z)
    refine Envelope.substitute F (fun x => ∑ z, X (Function.update x i z))
      (fun _ _ => by simp [F]) ?_ (fun _ h => subset_cone _ (T.sum h i)) hf
    intro a x
    funext y
    simp only [F,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem envelope_closed [Fintype I] {s : I → σ} {f g : Tuple D s → ℂ}
    (hf : T.envelope.has s f) (h : PowerClosure f g) : T.envelope.has s g := by
  intro p hp
  apply h
  intro n _
  exact T.envelope.powers hf n p hp

end Tables

end Holant.ClassicalSum

