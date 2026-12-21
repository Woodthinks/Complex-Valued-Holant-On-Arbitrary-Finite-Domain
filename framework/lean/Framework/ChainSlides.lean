import Framework.JordanSteps

/-! The tensor sliding equation is the equality of two one-port contractions. One step transfers a power between any two Jordan chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix PortSpan Incidence Structure
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]
variable {n : ℕ} (f : Tensor D n)

def Slides (M : Matrix D D ℂ) (g : Tensor D n) :=
  ∀ i j, localize g (atSite i M)=localize g (atSite j M)

theorem forward (i : Fin n) (y : Fin n → D) :
    localize f (atSite i (shift J)) y=
      if J.a (y i) < J.w (y i) then f (Function.update y i (J.up (y i))) else 0 := by
  have z := one_site f i (shift J)ᵀ y
  rw [transpose_transpose] at z
  rw [z,Matrix.mulVec,dotProduct]
  by_cases t : J.a (y i) < J.w (y i) <;> simp [column,t,slice]

theorem move (s : Slides (shift J) f) (y : Fin n → D)
    (i j : Fin n) (h : i≠j) (u : 0<J.a (y j)) (v : f y≠0) :
    J.a (y i) < J.w (y i) ∧
    f (Function.update (Function.update y j (J.down (y j))) i (J.up (y i)))≠0 := by
  let x := Function.update y j (J.down (y j))
  have e := congrFun (s i j) x
  obtain ⟨a,b,c⟩ := J.before (y j) u
  have d := J.bounded (y j)
  rw [forward,forward] at e
  unfold x at e
  rw [Function.update_self,Function.update_of_ne h,ite_eq_left
    (show J.a (J.down (y j)) < J.w (J.down (y j)) from by omega),
    c,Function.update_idem,Function.update_eq_self] at e
  split at e
  · exact ⟨by assumption,e.symm ▸ v⟩
  exact (v e.symm).elim

end Holant.Framework.Sliding
