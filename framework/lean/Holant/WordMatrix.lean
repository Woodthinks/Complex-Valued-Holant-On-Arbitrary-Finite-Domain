import Holant.Words

/-! Concrete matrix coordinates for a tensor power of left translation.
The same construction acts on rectangular tables after a prescribed map. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Matrix Module
variable {D E I J : Type} {K : Type}

def tab (A : Matrix D E K) (x : D × E) : K := A x.1 x.2

def mat (v : D × E → K) : Matrix D E K := Matrix.of fun i j => v (i,j)

@[simp] theorem mat_tab (A : Matrix D E K) : mat (tab A) = A := rfl
@[simp] theorem tab_mat (v : D × E → K) : tab (mat v) = v := rfl

variable [Field K]

def liftLeft (E : Type) [DecidableEq E] (B : Matrix D D K) :
    Matrix (D × E) (D × E) K :=
  Matrix.of fun x y => if x.2 = y.2 then B x.1 y.1 else 0

def tensor (n : ℕ) (B : Matrix I I K) : Matrix (Fin n → I) (Fin n → I) K :=
  Matrix.of fun x y => ∏ i, B (x i) (y i)

theorem regular_matrix {f : (I → ℂ) → Matrix D D ℂ} [DecidableEq E]
    (h : ∀ i j, Regular (fun x => f x i j)) (i j : D × E) :
    Regular (fun x => liftLeft E (f x) i j) := by
  simp only [liftLeft,Matrix.of_apply]
  split <;> first | exact h _ _ | exact Regular.const _

theorem regular_tensor {f : (I → ℂ) → Matrix J J ℂ} (n : ℕ)
    (h : ∀ i j, Regular (fun x => f x i j)) (i j : Fin n → J) :
    Regular (fun x => tensor n (f x) i j) := by
  simp only [tensor,Matrix.of_apply]
  exact Regular.prod fun k => h (i k) (j k)

theorem regular_left [Fintype D] (A : Matrix D D ℂ) (x : D × E) :
    Regular (fun v : D × E → ℂ => tab (A * mat v) x) := by
  simp only [tab,Matrix.mul_apply,mat,Matrix.of_apply]
  exact Regular.sum fun i => (Regular.const _).mul (Regular.var _)

theorem regular_right [Fintype E] (A : Matrix E E ℂ) (x : D × E) :
    Regular (fun v : D × E → ℂ => tab (mat v * A) x) := by
  simp only [tab,Matrix.mul_apply,mat,Matrix.of_apply]
  exact Regular.sum fun i => (Regular.var _).mul (Regular.const _)

theorem tensor_mul [Fintype I] (n : ℕ) (B C : Matrix I I K) :
    tensor n (B*C) = tensor n B * tensor n C := by
  ext i j
  simp only [tensor,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem tensor_one [DecidableEq I] (n : ℕ) :
    tensor n (1 : Matrix I I K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

theorem tensor_action [Fintype I] (n : ℕ) (A : Matrix I I ℂ) (x : I → ℂ) :
    tensor n A *ᵥ power n x = power n (A *ᵥ x) :=
  liftPower_power n A x

theorem tensor_map (n : ℕ) (A : Matrix I I K) (ι : K →+* ℂ) :
    (tensor n A).map ι = tensor n (A.map ι) := by
  ext i j
  simp [tensor,map_prod]

variable [DecidableEq E]

theorem left_mul [Fintype D] [Fintype E] (B C : Matrix D D K) :
    liftLeft E (B*C) = liftLeft E B * liftLeft E C := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j = l <;> simp [liftLeft,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,h]

theorem left_one [DecidableEq D] : liftLeft E (1 : Matrix D D K) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j = l <;> simp [liftLeft,Matrix.one_apply,h]

theorem left_action [Fintype D] [Fintype E] (A : Matrix D D K) (B : Matrix D E K) :
    liftLeft E A *ᵥ tab B = tab (A * B) := by
  ext ⟨i,j⟩
  simp [mulVec,dotProduct,liftLeft,Fintype.sum_prod_type,ite_mul,tab,Matrix.mul_apply]

theorem left_map (A : Matrix D D K) (ι : K →+* ℂ) :
    (liftLeft E A).map ι = liftLeft E (A.map ι) := by
  ext i j
  simp [liftLeft,apply_ite ι]

end Holant.Interpolation
