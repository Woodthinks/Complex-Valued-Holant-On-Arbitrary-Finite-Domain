import Holant.ClassicalTurnChange
import Holant.ChannelFlagSaturatedAct

/-!
# Reading a local filter on individual slots

On each sector the uncentered part contributes a single vertex
amplitude. The other factors are exponentials of the centered real
directions, one per slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Channel.Saturation

def weight (u t : ℝ) : ℂ := angleUnit t * (Real.exp (1/2*u) : ℂ)

theorem weight_ne (u t : ℝ) : weight u t ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (by simp)

theorem weight_add (u t v s : ℝ) :
    weight (u+v) (t+s) = weight u t * weight v s := by
  rw [weight,weight,weight,angle_add,mul_add,Real.exp_add,Complex.ofReal_mul]
  ac_rfl

theorem weight_sum {I : Type} (s : Finset I) (u t : I → ℝ) :
    weight (∑ i ∈ s, u i) (∑ i ∈ s, t i) = ∏ i ∈ s, weight (u i) (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight,angleUnit]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,
      weight_add,ih]

end Slot.Toral

namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Slot.Toral Channel.Saturation Channel.Filtration.Local Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} (A : W.Diagonal r) {v : V} (a : W.LabelsAt v)
  (w t : Directions (r.localDirections v)) (H : Physical S)

def weightAt (i : W.Positions v) (x : W.Row v a i) :=
  Slot.Toral.weight (directionAt A a i (r.angles w i.1) x) (directionAt A a i (r.angles t i.1) x)

include H in
theorem branch_multiplier :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (x : Config (W.Row v a)) (y : Config (Local I N.Kept v)),
      (∀ j, Slot.Toral.view (N.rotated r.Q ⟨v,j⟩)
        ((W.grids v j).V (a j)) ((A ⟨v,j⟩).F (a j))
        (y j) (Slot.Array.group (W.grids v) a x j) ≠ 0) →
      r.multiplier w t (fun j => r.a ⟨v,j⟩ (y j)) =
        c * ∏ i, weightAt A a w t i (x i) := by
  choose b hb using fun j => (A ⟨v,j⟩).decompose (a j) H (w j).property
  choose d hd using fun j => (A ⟨v,j⟩).decompose (a j) H (t j).property
  refine ⟨Slot.Toral.weight (∑ j, b j) (∑ j, d j),Slot.Toral.weight_ne _ _,?_⟩
  intro x y hy
  have hu (j : I v) : r.angles w j (y j) =
      b j + ∑ i, directionAt A a (⟨j,i⟩ : W.Positions v) (r.angles w j) (x ⟨j,i⟩) :=
    (((A ⟨v,j⟩).fit (a j)).reads _ _ (hy j) _ (w j).property).trans (hb j _)
  have ht (j : I v) : r.angles t j (y j) =
      d j + ∑ i, directionAt A a (⟨j,i⟩ : W.Positions v) (r.angles t j) (x ⟨j,i⟩) :=
    (((A ⟨v,j⟩).fit (a j)).reads _ _ (hy j) _ (t j).property).trans (hd j _)
  rw [Toral.multiplier,← angle_sum]
  change Slot.Toral.weight (∑ j, r.angles w j (y j)) (∑ j, r.angles t j (y j)) = _
  simp only [hu,ht,Finset.sum_add_distrib]
  rw [weight_add]
  congr 1
  rw [Fintype.prod_sigma]
  rw [Slot.Toral.weight_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Slot.Toral.weight_sum]
  rfl

end Sites.Selection

end Holant.Pauli

