import Holant.SixBend

/-! If a rank bound is attained on a diagonal submatrix, the pivot
rows determine the entire column space. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


open Module

theorem pivot_columns [Fintype X] {N : Op X} (e : Fin n → X)
    (hn : ∀ i, N (e i) (e i) ≠ 0) (ho : ∀ i j, i ≠ j → N (e i) (e j) = 0)
    (hr : N.rank ≤ n) (x y : X) (z : ℂ)
    (hz : ∀ i, N (e i) x = z * N (e i) y) :
    ∀ u, N u x = z * N u y := by
  let V := LinearMap.range N.mulVecLin
  let f : V →ₗ[ℂ] Fin n → ℂ :=
    { toFun w i := w.val (e i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc (u : X) : N.col u ∈ V :=
    ⟨Pi.single u 1,Matrix.mulVec_single_one _ _⟩
  have hs : Function.Surjective f := by
    intro b
    let v (j : Fin n) : V := ⟨N.col (e j),hc _⟩
    refine ⟨∑ j, (b j / N (e j) (e j)) • v j, ?_⟩
    rw [map_sum]
    funext i
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single i]
    · exact div_mul_cancel₀ _ (hn i)
    · intro j _ hj
      change _ * N (e i) (e j) = 0
      rw [ho _ _ (Ne.symm hj),mul_zero]
    · simp
  have hf : Function.Injective f := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin] at h
    change finrank ℂ V ≤ n at hr
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have h : (⟨N.col x,hc x⟩ : V) = z • (⟨N.col y,hc y⟩ : V) := hf (funext hz)
  exact fun u => congrFun (congrArg Subtype.val h) u

end Holant.Six
