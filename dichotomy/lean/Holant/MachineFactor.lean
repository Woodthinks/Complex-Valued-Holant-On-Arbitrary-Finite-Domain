import Holant.MachinePolarAdmits
import Holant.MachineJoin

/-!
# Support search for products of quadratic factors

The support of a product is the intersection of the factor supports.
Their common affine operation is proof data. The zero-factor case
is handled by including the universal relation.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar
open Transitions ClassicalSum

variable {ι K : Type} {D : ι → Type} [Field K] [∀ i, AddCommGroup (D i)]

structure Factor (D : ι → Type) (K : Type) [Field K] [∀ i, AddCommGroup (D i)] where
  scope : List ι
  value : Row D → K
  regular : Regular value
  depends : ∀ x y, (∀ i ∈ scope, x i = y i) → value x = value y

variable [DecidableEq ι] [DecidableEq K] (L : Learning.Catalog D) (z : Row D)
variable {n : ℕ} (t : Fin n → Factor D K)

def Factor.constraint (a : Factor D K) : Constraint D :=
  Constraint.bounded L z a.scope (fun x => decide (a.value x ≠ 0))

theorem Factor.sound (a : Factor D K) : (a.constraint L z).Sound := by
  apply Constraint.bounded_sound
  intro x y h
  simp only [a.depends x y h]

theorem Factor.closed (a : Factor D K) : Stable (affine D) (a.constraint L z).rel := by
  intro x y r hx hy hr
  exact decide_eq_true (a.regular.stable (of_decide_eq_true hx)
    (of_decide_eq_true hy) (of_decide_eq_true hr))

def constraints :=
  Constraint.withBase (Constraint.universal z) (fun i => (t i).constraint L z)

theorem constraints_sound (i : Fin (n+1)) : (constraints L z t i).Sound := by
  cases i using Fin.cases with
  | zero => exact Constraint.universal_sound z
  | succ i => exact (t i).sound L z

theorem constraints_closed (i : Fin (n+1)) :
    Stable (affine D) (constraints L z t i).rel := by
  cases i using Fin.cases with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ i => exact (t i).closed L z

theorem product_support :
    {x | ∀ i, (constraints L z t i).test x = true} = nz (fun x => ∏ i, (t i).value x) := by
  ext x
  rw [Set.mem_ofPred_eq,constraints,Constraint.withBase_iff]
  change true = true ∧ (∀ i, decide ((t i).value x ≠ 0) = true) ↔ (∏ i, (t i).value x) ≠ 0
  simp [Finset.prod_ne_zero_iff]

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

theorem sum_correct {p d : ℕ} [CharP K p] (hp : ∀ i, Fintype.card (D i) < p)
    (hd : ∀ i, Fintype.card (D i) ≤ d + 1) :
    evaluate L d (Constraint.joinAll L d (constraints L z t)) (fun x => ∏ i, (t i).value x) =
      ∑ x, ∏ i, (t i).value x := by
  have s := Constraint.joinAll_correct L hd (constraints_sound L z t) (constraints_closed L z t)
  rw [product_support] at s
  exact evaluate_correct L hd (admits L hp) (Regular.product (fun i => (t i).regular)) s

end Holant.Oracle.Polar
