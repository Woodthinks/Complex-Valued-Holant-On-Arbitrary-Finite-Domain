import Holant.ChannelFlagForms
import Holant.ChannelFlagSignedDoubled

/-!
# Splitting all fine components together

There is one correction on each carrier. It is shared by all tuples
which use that carrier, independently of their number and incidence.
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

open Rigid

namespace Form

variable {T : Type*} (A : T → Form K X)

def Seeds (i : J) := ∃ t, ∃ r, (A t).reg r = i

inductive Occurs : ∀ i j, Bool → Bool → Map K (X i) (X j) → Prop where
  | pair (t : T) (r : (A t).R) :
    Occurs ((A t).src r) ((A t).dst r) ((A t).a r) ((A t).b r) ((A t).M r)

def Budget (N : ℕ) : Prop :=
  ((∃ s, Oriented (Occurs A) (Seeds A) s) ∧
    (paths (unbound (Occurs A) (Seeds A))).Limited N) ∨
  SignedBudget (Occurs A) (Seeds A) N

variable {A} {N : ℕ} {w : Weights ℝ X} {g : Frames K X} {c : T → ℝ}

theorem split_all (hb : Budget A N) (hp : N < ringChar K)
    (hc : ∀ i, ∑ x, w i x = 0)
    (h : ∀ t x, (A t).primal g x ≠ 0 → (A t).weight w x ≤ c t)
    (hd : ∀ t x, (A t).dual g x ≠ 0 → c t ≤ (A t).weight w x) :
    ∃ B : Frames K X, (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧
      ∀ t x, (A t).primal (B*g) x ≠ 0 → (A t).weight w x = c t := by
  have he (t : T) := (A t).separate hc (h t) (hd t)
  have hz : ∀ i, Seeds A i → ∀ x, w i x = 0 := by
    rintro _ ⟨t,r,rfl⟩
    exact (he t).1 r
  have hk : Kept (Occurs A) w g := by
    intro i j a b M e
    cases e with
    | pair t r => exact (he t).2.2 r
  have hs : ∃ B : Frames K X, (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧
      Fixed (Occurs A) w (B*g) := by
    rcases hb with ⟨⟨s,ha⟩,h₁⟩|h₂
    · exact oriented_split ha h₁ hp hc hk hz
    exact signed_split h₂ hp hk hz
  obtain ⟨B,hB,hu⟩ := hs
  refine ⟨B,hB,fun t x hx => ?_⟩
  have h₁ (i : (A t).U) : (A t).regw w i (x.1 i) = 0 :=
    (turned_zero _).mpr ((he t).1 i) _
  have h₂ (r : (A t).R) : (A t).dstw w r (x.2.2 r) - (A t).srcw w r (x.2.1 r) = 0 :=
    sub_eq_zero.mpr (hu _ _ _ _ _ (.pair t r) _ _
      ((prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) r (mem_univ r)))
  simp only [weight,Rigid.score,h₁,h₂,(he t).2.1,sum_const_zero,add_zero]

end Form


end Link
end Holant.Channel.Filtration
