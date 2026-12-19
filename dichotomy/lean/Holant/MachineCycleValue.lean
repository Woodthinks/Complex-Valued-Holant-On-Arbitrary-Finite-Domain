import Holant.MachineTour
import Holant.ClassicalWalk

/-!
# The exact trace formula for a permutation of pure positions

A wire receives a single spin. Each step has its own matrix.
A loop has length one, contributing the ordinary trace.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open ClassicalSum.Cycle

variable {n d : ℕ} {K : Type} [Field K] (π : Equiv.Perm (Fin n))
variable (M : Fin n → Matrix (Fin d) (Fin d) K)
def walk (i : Fin (count π)) : Walk K where
  dim := d
  steps := steps π i
  matrices j := M (flatten π ⟨i,j⟩)

def route := List.ofFn (walk π M)

def scalar : K := ∑ x : Fin n → Fin d, ∏ i, M i (x i) (x (π i))

def rows (d : ℕ) : (Fin n → Fin d) ≃ ∀ i, Fin (steps π i + 1) → Fin d :=
  (Equiv.arrowCongr (flatten π).symm (Equiv.refl _)).trans
    (Equiv.piCurry (fun i (_ : Fin (steps π i + 1)) => Fin d))

theorem term (x : Fin n → Fin d) :
    (∏ i, M i (x i) (x (π i))) =
      ∏ i, ∏ j, (walk π M i).matrices j (rows π d x i j)
        (rows π d x i (finRotate _ j)) := by
  rw [← (flatten π).prod_comp (fun i => M i (x i) (x (π i))),Fintype.prod_sigma]
  have cell (i j) : rows π d x i j = x (flatten π ⟨i,j⟩) := rfl
  simp only [walk,cell,next]
  rfl

theorem scalar_eq : scalar π M = Walk.product (route π M) := by
  rw [Walk.product_correct,route,List.map_ofFn,Fin.prod_ofFn,scalar]
  simp only [Function.comp_apply,Walk.contraction]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (rows π d) _ _ (term π M)

end Holant.Oracle.Tour
