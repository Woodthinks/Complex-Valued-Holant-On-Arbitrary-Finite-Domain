import Holant.ClassicalTerminal
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Contraction of unregistered cycles

The path and rotation decomposition used in Holant.CookTrace is applied
here to arbitrary matrices over the evaluation field. It reduces a pure
cycle of any positive length to one actual matrix trace.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

namespace Cycle

open Matrix

variable {n : ℕ} {D K : Type} [Fintype D] [Field K]

def path (A : Fin (n+1) → Matrix D D K) (a b : D) :=
  ∑ x : Fin n → D, ∏ i : Fin (n+1), A i
    (Fin.cons (α := fun _ => D) a x i) (Fin.snoc (α := fun _ => D) x b i)

theorem path_step (A : Fin (n+2) → Matrix D D K) (a b : D) :
    path A a b = ∑ z, A 0 a z * path (fun j => A j.succ) z b := by
  unfold path
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show (Fin.consEquiv (fun _ : Fin (n+1) => D)) (z,x) =
    Fin.cons (α := fun _ => D) z x from rfl]
  simp only [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

variable [DecidableEq D]

theorem path_product (A : Fin (n+1) → Matrix D D K) (a b : D) :
    path A a b = (List.ofFn A).prod a b := by
  induction n generalizing a with
  | zero => simp [path,Fin.snoc_zero]
  | succ n ih =>
    rw [path_step,List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun z _ => congrArg (A 0 a z * ·) (ih _ z))

theorem cycle_product (A : Fin (n+1) → Matrix D D K) :
    (∑ x : Fin (n+1) → D, ∏ i, A i (x i) (x (finRotate _ i))) =
      (List.ofFn A).prod.trace := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp,Fintype.sum_prod_type,
    Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply,← path_product]
  simp only [path,Fin.consEquiv_apply,Fin.snoc_eq_cons_rotate]

structure Walk (K : Type) where
  dim : ℕ
  steps : ℕ
  matrices : Fin (steps+1) → Matrix (Fin dim) (Fin dim) K

namespace Walk

variable (W : Walk K)

def value : K := (List.ofFn W.matrices).prod.trace

def contraction : K :=
  ∑ x : Fin (W.steps+1) → Fin W.dim, ∏ i, W.matrices i (x i) (x (finRotate _ i))

theorem value_correct : W.value = W.contraction := (cycle_product W.matrices).symm

def product (L : List (Walk K)) := (L.map value).prod

theorem product_correct (L : List (Walk K)) :
    product L = (L.map contraction).prod := by
  simp only [product,show value (K := K) = contraction from funext value_correct]

theorem product_live (L : List (Walk K)) :
    product L ≠ 0 ↔ ∀ w ∈ L, w.value ≠ 0 := by
  induction L with
  | nil => simp [product]
  | cons w L ih =>
    rw [List.forall_mem_cons,← ih]
    exact mul_ne_zero_iff

end Walk

end Cycle

end Holant.ClassicalSum

