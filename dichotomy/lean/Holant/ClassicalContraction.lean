import Holant.ClassicalOrientation
import Holant.ClassicalKron

/-!
# The value after changes of incidence coordinates

An independent rectangular inclusion can be used at every incidence.
The resulting edge matrix is the bilinear pairing of the inclusions.
All statements are for the original complex value, with no unspecified
phase or normalization.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Sites

open Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)
  {J : (Σ v, I v) → Type} [∀ p, Fintype (J p)]
  (U : ∀ p, Matrix (B p) (J p) ℂ)
  (g : LocalKet I J)

def bond (t : N.Sources) : Matrix (J t.val) (J (N.σ t.val)) ℂ :=
  Matrix.of fun a b => ∑ x, U t.val x a * U (N.σ t.val) (N.e t.val x) b

def contraction :=
  ∑ y : Assignment I J, (∏ v, g v (y v)) *
    ∏ t : N.Sources, N.bond U t (row y t.val) (row y (N.σ t.val))

variable [∀ p, DecidableEq (B p)]

def weight (y : Assignment I J) (t : N.Sources) (x : N.Ends t) :=
  (U t.val x.1 (row y t.val) * U (N.σ t.val) x.2 (row y (N.σ t.val))) * N.delta t x.1 x.2

omit [DecidableEq V] [∀ p, Fintype (J p)] in
theorem weight_sum (y : Assignment I J) (t : N.Sources) :
    ∑ x, N.weight U y t x = N.bond U t (row y t.val) (row y (N.σ t.val)) := by
  rw [Fintype.sum_prod_type,bond,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (N.e t.val x)]
  · simp [weight,delta]
  · intro z _ hz
    simp [weight,delta,hz.symm]
  exact fun h => (h (Finset.mem_univ _)).elim

omit [∀ p, Fintype (J p)] in
theorem all_weights (y : Assignment I J) :
    (∑ x : Assignment I B, (∏ v, ∏ i, U ⟨v,i⟩ (x v i) (y v i)) *
      ∏ t : N.Sources, N.delta t (row x t.val) (row x (N.σ t.val))) =
    ∏ t : N.Sources, N.bond U t (row y t.val) (row y (N.σ t.val)) := by
  simp_rw [← N.weight_sum U y]
  rw [← N.sum_prod (N.weight U y)]
  apply Finset.sum_congr rfl
  intro x _
  have he := N.regroup (fun p => U p (row x p) (row y p))
  unfold weight
  rw [Finset.prod_mul_distrib,← he]
  rfl

theorem contraction_eq
    (h : ∀ v, kron (X := Local I B v) (Y := Local I J v) (fun i => U ⟨v,i⟩) *ᵥ g v = N.ket v) :
    N.value = N.contraction U g := by
  have hv (v : V) (x : Config (Local I B v)) :
      N.ket v x = ∑ y : Config (Local I J v), (∏ i, U ⟨v,i⟩ (x i) (y i)) * g v y := by
    rw [← h]
    rfl
  rw [N.value_eq,contraction]
  simp only [hv,Fintype.prod_sum,Finset.sum_mul]
  simp only [Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← N.all_weights U y,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc,mul_left_comm]

end Sites

end Holant.Pauli

