import Holant.SixEnvelope

/-! Product expansion along the third frame. Only equal labels contribute. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


def Factored (K : Op (Arms b c)) (B : ∀ i, Op (Fin (b i))) (C : ∀ i, Op (Fin (c i))) :=
  ∀ i d f u v, K (arm i d f) (arm i u v) = B i d u * C i f v

theorem factors {K : Op (Arms b c)} (h : Rectangular K) :
    ∃ B C, Factored K B C := by
  choose B C hf using h.2
  exact ⟨B,C,hf⟩

variable {K : Op (Arms b c)} {B : ∀ i, Op (Fin (b i))} {C : ∀ i, Op (Fin (c i))}

omit [Fintype X] [Fintype Y] in
theorem block_product (h : Rectangular K) (hf : Factored K B C)
    (M : Matrix X (Arms b c) ℂ) (N : Matrix Y (Arms b c) ℂ) (x : X) (y : Y) :
    (M * Kᵀ * Nᴴ) x y =
      ∑ i, ∑ d, ∑ f, ∑ u, ∑ v, M x (arm i u v) * (B i d u * C i f v) *
        star (N y (arm i d f)) := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro f _
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
  · unfold Factored at hf
    simp only [Fintype.sum_prod_type,sum_mul,Matrix.transpose_apply,
      Matrix.conjTranspose_apply,← hf,arm]
  · intro j _ hji
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
      mul_eq_zero_of_right _ (h.1 i j (Ne.symm hji) d f u v)
  simp

theorem mixed_columns (T W : Triangle X Y Z a b c) :
    T.ket * W.ketᴴ = T.xy.slice * (W.zf.valᴴ * T.zf.val)ᵀ * W.xy.sliceᴴ := by
  simp only [Triangle.ket,Triangle.zf,Matrix.transpose_mul,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,show W.U.columnsMatrixᵀᴴ = W.U.columnsMatrixᴴᵀ by ext; simp]

theorem commute_six {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (F : J → K → J → K → I → I → ℂ) :
    (∑ d, ∑ f, ∑ u, ∑ v, ∑ t, ∑ s, F d f u v t s) =
    (∑ s, ∑ t, ∑ f, ∑ v, ∑ d, ∑ u, F d f u v t s) := by
  let e : (J × K × J × K × I × I) ≃ (I × I × K × K × J × J) :=
    { toFun := fun (d,f,u,v,t,s) => (s,t,f,v,d,u)
      invFun := fun (s,t,f,v,d,u) => (d,f,u,v,t,s)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Equiv.sum_comp e (fun (s,t,f,v,d,u) => F d f u v t s)
  simpa only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk] using h

end Holant.Six
