import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-! Partitions of finite dependent assignments separate a product sum. -/
set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum.Block
open scoped BigOperators Classical

variable {E K : Type} [Fintype E] [DecidableEq E] [CommSemiring K] {D : E → Type}
  [∀ e, Fintype (D e)] (retained : E → Prop) [DecidablePred retained]

abbrev retainedAssignments := ∀ e : Subtype retained, D e.val
abbrev pureAssignments := ∀ e : {e // ¬ retained e}, D e.val

theorem split_assignment_sum (v : (∀ e, D e) → K)
    (u : retainedAssignments (D := D) retained → K)
    (t : pureAssignments (D := D) retained → K)
    (c : K)
    (hv : ∀ x, v x = c * u (fun e => x e.val) * t (fun e => x e.val)) :
    (∑ x, v x) = c * (∑ y, u y) * ∑ z, t z := by
  let e := Equiv.piEquivPiSubtypeProd retained D
  calc
    _ = ∑ z : retainedAssignments (D := D) retained × pureAssignments (D := D) retained,
        c * u z.1 * t z.2 := by
      apply Fintype.sum_equiv e
      intro x
      exact hv x
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,← Finset.sum_mul]


theorem split_site_assignment_sum {V : Type} [Fintype V] {J : V → Type} [∀ v, Fintype (J v)]
    (f : V → (∀ e, D e) → K)
    (u : V → retainedAssignments (D:=D) retained → K)
    (t : (Σ v, J v) → pureAssignments (D:=D) retained → K)
    (hf : ∀ x v, f v x = u v (fun e => x e.val) * ∏ j, t ⟨v,j⟩ (fun e => x e.val)) :
    (∑ x, ∏ v, f v x) =
      (∑ y, ∏ v, u v y) * ∑ z, ∏ p, t p z := by
  have hterm (x : ∀ e, D e) :
      (∏ v, f v x) = 1 * (∏ v, u v (fun e => x e.val)) * ∏ p, t p (fun e => x e.val) := by
    simp only [hf,Finset.prod_mul_distrib,one_mul]
    rw [Fintype.prod_sigma (fun p => t p (fun e => x e.val))]
  simpa only [one_mul] using split_assignment_sum retained (fun x => ∏ v, f v x)
    (fun y => ∏ v, u v y) (fun z => ∏ p, t p z) (1 : K) hterm
end Holant.ClassicalSum.Block
