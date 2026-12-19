import Holant.ChannelFlagScanAt

/-!
# Interpolation over the valuation ring

Only inverses of nonzero spectral values occur. Coincidences between
distinct nonzero eigenvalues after reduction are harmless.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

variable {J : Type} [Fintype J]

def ProductRule (D : (J → ℂ) → Op ℂ X) : Prop :=
  D 0 = 0 ∧ ∀ p q : J → ℂ, D (p*q) = D p * D q ∧ ∀ c : ℂ, ∀ t : J → ℂ,
    D (p + c • (q-t)) = D p + c • (D q - D t)

variable {D : (J → ℂ) → Op ℂ X} {p t : J → ℂ}

theorem ProductRule.solve (h : ProductRule D) (hp : At v G (D p))
    (hg : ∀ i, p i ≠ 0 → Good v (p i)) (ht : ∀ i, p i = 0 → t i = 0)
    (hy : At v G (D (p*t))) : At v G (D t) := by
  have step (s : Finset J) :
      ∃ q : J → ℂ, At v G (D q) ∧ (∀ i, p i = 0 → q i = 0) ∧ ∀ i ∈ s, q i = t i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by rw [h.1]; exact At.zero _ _,fun i _ => rfl,by simp⟩
    | @insert i s hn ih =>
      obtain ⟨q,hq,hz,he⟩ := ih
      by_cases h₀ : p i = 0
      · refine ⟨q,hq,hz,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|h₁
        · exact (hz _ h₀).trans (ht _ h₀).symm
        exact he j h₁
      refine ⟨q + (p i)⁻¹ • (p*t - p*q),?_,?_,?_⟩
      · rw [(h.2 q (p*t)).2, (h.2 p q).1]
        exact hq.add ((hy.sub (hp.mul hq)).smul (hg _ h₀).inv)
      · intro j hj
        simp [hj,hz j hj]
      intro j hj
      rcases mem_insert.mp hj with h₁|h₁
      · subst j
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,
          mul_sub,← mul_assoc,inv_mul_cancel₀ h₀,one_mul]
        ring
      simp [he j h₁]
  obtain ⟨q,hq,_,he⟩ := step univ
  rw [← show q = t from funext fun i => he _ (mem_univ i)]
  exact hq

def mask (p : J → ℂ) (j : J) : ℂ := if p j = 0 then 0 else 1

theorem ProductRule.project (h : ProductRule D) (hp : At v G (D p))
    (hg : ∀ i, p i ≠ 0 → Good v (p i)) : At v G (D (mask p)) := by
  apply h.solve hp hg (fun i hi => by simp [mask,hi])
  have he : p * mask p = p := funext fun i => by
    by_cases e : p i = 0 <;> simp [mask,e]
  rwa [he]

theorem ProductRule.invert (h : ProductRule D) (hp : At v G (D p))
    (hg : ∀ i, p i ≠ 0 → Good v (p i)) : At v G (D p⁻¹) := by
  apply h.solve hp hg (fun i hi => by simp [hi])
  have he : p * p⁻¹ = mask p := funext fun i => by
    by_cases e : p i = 0 <;> simp [mask,e]
  rw [he]
  exact h.project hp hg


end ReplayOp
end Holant.Channel.Filtration