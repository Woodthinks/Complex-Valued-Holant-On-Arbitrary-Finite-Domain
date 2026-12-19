import Holant.ClassicalTravel
import Holant.ChannelFlagMixture

/-!
# Marginal mass of each selected sector

Branch probabilities use the original ket. Thus their consistency
across wires does not depend on the weights chosen for normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli
namespace Flow

open Matrix Channel Cook.Directed Conditional Change Assembly
open scoped MatrixOrder ComplexOrder Classical

def mass {X : Type} [Fintype X] (f : X → ℂ) : ℂ := star f ⬝ᵥ f

theorem nonneg {X : Type} [Fintype X] (f : X → ℂ) : 0 ≤ mass f :=
  dotProduct_star_self_nonneg _

theorem positive {X : Type} [Fintype X] {f : X → ℂ} (hf : f ≠ 0) : 0 < mass f :=
  (nonneg f).lt_of_ne (Ne.symm (dotProduct_star_self_eq_zero.not.mpr hf))

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Fintype (J i)] {E : ∀ i, J i → Op (B i)}
  (f : Config B → ℂ)

theorem trace_mass {s : Finset I} {X : Type} [Fintype X] (A : Change.Bundle B s X) :
    trace (reduced f A) = mass f := by
  let M := Change.Bundle.view B sᶜ
  have hs := Fintype.sum_equiv (A.split M rfl).symm (fun p => f ((A.split M rfl).symm p) *
      star (f ((A.split M rfl).symm p))) (fun a => f a * star (f a)) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at hs
  simp only [trace,Matrix.diag_apply,reduced_entry f A M rfl]
  rw [mass,dotProduct_comm]
  exact hs

variable [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (J i)]

theorem split (h : ∀ u, Sectors (E u))
    (hs : ∀ u, (∑ k, E u k) * reduced f (Change.Bundle.one B u) =
      reduced f (Change.Bundle.one B u))
    (t : I) (j : J t) :
    trace (E t j * reduced f (Change.Bundle.one B t)) =
      ∑ a : Config J, if a t = j then mass (project E f a) else 0 := by
  let T := (h t).basis
  have hi := T.iso j
  have hp := T.proj j
  have he := Filtration.Positive.mixture f t h hi hp hs
  have hu (M : Op (B t)) :
      trace ((T.inc j)ᴴ * M * T.inc j) = trace (E t j * M) := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hp]
  rw [← hu,he,trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hu]
  have hv := project_inside h f a t
  by_cases ha : a t = j
  · rw [ite_eq_left ha,← ha,hv,trace_mass]
  rw [ite_eq_right ha,← hv,← Matrix.mul_assoc,(h t).orth _ _ (Ne.symm ha),Matrix.zero_mul,
    Matrix.trace_zero]

end Flow

end Holant.Pauli

