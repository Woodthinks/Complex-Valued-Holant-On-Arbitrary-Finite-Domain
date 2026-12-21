import Framework.ChainEdges

/-! The shift is nilpotent. Its two coordinate Gram matrices are the projections away from the tops and bottoms of the chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]

theorem zero_row (n : ℕ) (x y : D) (h : J.a x < n) : ((shift J)^n) x y=0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',shift_left]
    split
    · rename_i t
      have := (J.before _ t).1
      exact ih _ (by omega)
    rfl

theorem nilpotent : IsNilpotent (shift J) := by
  refine ⟨(∑ x, J.a x)+1,?_⟩
  ext x y
  apply zero_row
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := J.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

def indicator (p : D → Prop) [DecidablePred p] := diagonal (fun x => if p x then (1:ℂ) else 0)

theorem source : (shift J)ᵀ*shift J=indicator (fun x => J.a x<J.w x) := by
  ext x y
  rw [raise_left,indicator,diagonal_apply]
  by_cases t : J.a x < J.w x
  · obtain ⟨d,_,k⟩ := J.step _ t
    simp [t,row,d,k]
  simp [t]

theorem target : shift J*(shift J)ᵀ=indicator (fun x => 0<J.a x) := by
  ext x y
  rw [shift_left,indicator,diagonal_apply]
  by_cases t : 0<J.a x
  · obtain ⟨d,r,k⟩ := J.before _ t
    have := J.bounded x
    have u : J.a (J.down x)<J.w (J.down x) := by omega
    simp [t,column,u,k,eq_comm]
  simp [t]

theorem adjacent : shift J*(shift J)ᵀ*shift J=shift J := by
  ext x y
  rw [target,indicator,Matrix.diagonal_mul]
  by_cases b : 0 < J.a x <;> simp [row,b]

end Holant.Framework.Sliding
