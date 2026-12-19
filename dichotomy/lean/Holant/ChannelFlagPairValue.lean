import Holant.ChannelFlagForms

/-!
# Entry formula for simultaneous pure-pair transports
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

variable {P Q : J → Type} [∀ j, Fintype (P j)] [∀ j, Fintype (Q j)]
  [∀ j, DecidableEq (P j)] [∀ j, DecidableEq (Q j)] [Fintype J] [DecidableEq J]

theorem pairs_value (A : Pairs K P Q) (g : Frames K P) (h : Frames K Q)
    (x : Word P) (y : Word Q) :
    (∏ r, (framed (g r) (h r) (A r)).val (y r) (x r)) =
    ∑ a : Word P, ∑ b : Word Q,
      (∏ r, (g r).inv (a r) (x r) * (h r).val (y r) (b r)) *
      ∏ r, (A r).val (b r) (a r) := by
  let m (r : J) (i : P r) (j : Q r) :=
    (g r).inv i (x r) * (h r).val (y r) j * (A r).val j i
  have e (r : J) : (framed (g r) (h r) (A r)).val (y r) (x r) = ∑ i, ∑ j, m r i j := by
    simp only [framed,Matrix.mul_apply,sum_mul,m]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [Fintype.prod_sum (κ := P) (fun r i => ∑ j, m r i j)]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum (κ := Q) (fun r j => m r (a r) j)]
  exact sum_congr rfl fun b _ => prod_mul_distrib

theorem opposite_value (g : Frames K P) (d : Word P → K) (x : Word P) :
    opposite g d x = forward (fun i => face true (g i)) d x := by
  change (∑ y, d y * ∏ i, (g i).inv (y i) (x i)) =
    ∑ y, (∏ i, (g i).inv (y i) (x i)) * d y
  exact sum_congr rfl fun y _ => mul_comm _ _


end Link
end Holant.Channel.Filtration