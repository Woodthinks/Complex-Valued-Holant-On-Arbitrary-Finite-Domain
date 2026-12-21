import Holant.Network
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Synchronized copies use the same diagram, not independent gadgets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework
open Matrix
open scoped Kronecker ComplexConjugate

namespace Twin
variable {I V E B D L : Type} {r : I → ℕ}

def labels (f : (i : I) → (Fin (r i) → D) → ℂ)
    (g : (i : I) → (Fin (r i) → L) → ℂ) (i : I) (x : Fin (r i) → D × L) :=
  f i (fun j => (x j).1) * g i (fun j => (x j).2)

variable (G : Wiring r V E B)
  (f : (i : I) → (Fin (r i) → D) → ℂ) (g : (i : I) → (Fin (r i) → L) → ℂ)
  [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]

theorem synchronized (x : B → D × L) :
    G.eval (labels f g) x =
      G.eval f (fun j => (x j).1) * G.eval g (fun j => (x j).2) := by
  unfold Wiring.eval
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow E (fun _ => D) (fun _ => L))
  intro a
  unfold Wiring.term labels
  rw [Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    apply congrArg
    funext j
    unfold Wiring.port
    cases G.pin ⟨v,j⟩ <;> rfl
  · refine Finset.prod_congr rfl fun v _ => ?_
    apply congrArg
    funext j
    unfold Wiring.port
    cases G.pin ⟨v,j⟩ <;> rfl

def sharp (f : (i : I) → (Fin (r i) → D) → ℂ) :=
  labels f (fun i x => conj (f i x))

theorem sharp_eval (x : B → D × D) :
    G.eval (sharp f) x =
      G.eval f (fun j => (x j).1) * conj (G.eval f (fun j => (x j).2)) := by
  rw [sharp,synchronized]
  simp only [Wiring.eval,Wiring.term,map_sum,map_prod]

end Twin

def sharp {D : Type} (M : Matrix D D ℂ) := M ⊗ₖ (M.map conj)

variable {D : Type} (M : Matrix D D ℂ)

theorem sharp_scale (z : ℂ) : sharp (z • M) = (z * conj z) • sharp M := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [sharp,kronecker_apply,map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem sharp_mul [Fintype D] (N : Matrix D D ℂ) :
    sharp (M*N) = sharp M * sharp N := by
  rw [sharp,sharp,sharp,Matrix.map_mul,Matrix.mul_kronecker_mul]

end Holant.Framework
