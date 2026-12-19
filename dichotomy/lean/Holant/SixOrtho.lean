import Holant.SixAmbient

/-! The orthogonal projection is recovered from the range of the
physical channel without choosing bases in the null spaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Blocks
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

theorem mult_pos (i : Fin M.n) : 0 < (M.b i : ℂ) := by
  apply Nat.cast_pos.mpr
  by_contra! h
  let : IsEmpty (M.B i) := ⟨fun j => by have := j.isLt; omega⟩
  have he := (M.beta i).total
  simp at he

theorem shared_pairing (i : Fin M.n) (a d u v : M.A i) :
    trace ((M.shared i a d)ᴴ * M.shared i u v) =
      if a = u then (if d = v then (M.b i : ℂ) else 0) else 0 := by
  rw [M.shared_adj]
  by_cases ha : a = u
  · subst u
    by_cases hd : d = v
    · subst v
      simp [shared,Matrix.sum_mul,Matrix.mul_sum,Frame.unit_mul,Matrix.trace_sum,Frame.unit_trace,B]
    simp [shared,Matrix.sum_mul,Matrix.mul_sum,Frame.unit_mul,Matrix.trace_sum,Frame.unit_trace,hd]
  simp [shared,Matrix.sum_mul,Matrix.mul_sum,Frame.unit_mul,ha]

theorem shared_disjoint (i j : Fin M.n) (hij : i ≠ j) (a d : M.A i) (u v : M.A j) :
    (M.shared i a d)ᴴ * M.shared j u v = 0 := by
  rw [M.shared_adj]
  have hn (b : M.B i) (c : M.B j) :
      (⟨i,a,b⟩ : M.AB) ≠ ⟨j,u,c⟩ := fun e => hij (congrArg Sigma.fst e)
  simp only [shared,Matrix.mul_sum,Matrix.sum_mul,Frame.unit_mul,hn,↓reduceIte,sum_const_zero]

def projector := ∑ i, ∑ a : M.A i, ∑ b : M.A i, (M.b i : ℂ)⁻¹ • outer (M.shared i a b)

theorem projector_pos : M.projector.PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun _ _ =>
    Matrix.posSemidef_sum _ fun _ _ => (Matrix.posSemidef_vecMulVec_self_star _).smul
      (inv_nonneg.mpr (M.mult_pos i).le)

theorem fixed_shared (j : Fin M.n) (u v : M.A j) :
    action M.projector (M.shared j u v) = M.shared j u v := by
  simp only [projector,action_sum,action_smul,action_outer,smul_smul]
  rw [sum_eq_single j]
  · simp [M.shared_pairing,ite_smul, inv_mul_cancel₀ (M.mult_pos j).ne']
  · intro i _ hij
    simp only [M.shared_disjoint i j hij, Matrix.trace_zero, mul_zero,zero_smul,sum_const_zero]
  · simp

theorem on_shared_image {T : Op (X × X)} (ht : ∀ i a d,
    action T (M.shared i a d) = M.shared i a d) (w : ∀ i, M.A i → M.A i → ℂ) :
    action T (∑ i, ∑ a, ∑ d, w i a d • M.shared i a d) =
      ∑ i, ∑ a, ∑ d, w i a d • M.shared i a d := by
  have hl : ∀ B : Op X, action T B =
      (pack.symm.toLinearMap.comp ((Matrix.mulVecLin T).comp pack.toLinearMap)) B :=
    fun _ => rfl
  simp only [hl] at ht ⊢
  simp only [map_sum,map_smul,ht]

variable [DecidableEq X] [DecidableEq Y]

theorem projector_support :
    SupportOf (returnMatrix M.kraus * (returnMatrix M.kraus)ᴴ) M.projector := by
  apply range_support M.projector_pos.isHermitian.eq
  · apply action_injective
    intro D
    rw [action_mul,return_action,ambientS,M.ambient_formula]
    exact M.on_shared_image M.fixed_shared _
  · apply action_injective
    intro D
    rw [action_mul]
    have hs (i : Fin M.n) (a b : M.A i) :
        action (returnMatrix M.kraus) (M.shared i a b) = M.shared i a b := by
      rw [return_action,M.ambient_fixed]
    simp only [projector,action_sum,action_smul,action_outer,smul_smul]
    exact M.on_shared_image hs _

end Holant.Channel.Blocks
