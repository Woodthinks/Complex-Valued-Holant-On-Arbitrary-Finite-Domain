import Framework.Transfer

/-! Pulling arbitrary inserted operators through a rectangular change of states. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Bond
open Matrix
variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → (Fin (r i) → D) → ℂ) (U : Matrix D L ℂ)

omit [Fintype L] in
theorem weight_change (y : E × Bool → L) :
    weight G (change f U) y =
      ∑ w : E × Bool → D, weight G f w * ∏ p, U (w p) (y p) := by
  classical
  let a : (E × Bool → D) ≃ ((v : V) → Fin (r (G.label v)) → D) :=
    ((ports G).symm.arrowCongr (Equiv.refl D)).trans
      (Equiv.piCurry fun (v : V) (_ : Fin (r (G.label v))) => D)
  symm
  unfold weight change
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv a
  intro w
  rw [← (ports G).prod_comp (fun p => U (w p) (y p)), Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  rfl

omit [Fintype D] in
theorem entry (M : Matrix L L ℂ) (i j : D) :
    (U*M*Uᵀ) i j = ∑ p : L × L, U i p.1 * U j p.2 * M p.1 p.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [transpose_apply,mul_right_comm]

omit [Fintype D] in
theorem pull_slots (M : E → Matrix L L ℂ) (w : E × Bool → D) :
    (∏ e, (U*M e*Uᵀ) (w (e,false)) (w (e,true))) =
      ∑ y : E × Bool → L, (∏ p, U (w p) (y p)) *
        ∏ e, M e (y (e,false)) (y (e,true)) := by
  simp only [entry,Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv ((Equiv.curry E Bool L).trans
    (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd L))
  intro y
  rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool,mul_comm (U (w (e,true)) _)]
  rfl

theorem pull (M : E → Matrix L L ℂ) :
    value (weight G (change f U)) M =
      value (weight G f) (fun e => U*M e*Uᵀ) := by
  unfold value
  simp only [weight_change, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pull_slots, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

omit [DecidableEq E] in
theorem trace_ext [DecidableEq D] {A B : Matrix D D ℂ}
    (h : ∀ X, trace (X*A) = trace (X*B)) : A = B := by
  ext i j
  simpa only [trace_single_mul,one_smul] using h (Matrix.single j i 1)

theorem pull_cut [DecidableEq D] [DecidableEq L] (M : E → Matrix L L ℂ) (e : E) :
    cut (weight G (change f U)) M e =
      Uᵀ * cut (weight G f) (fun a => U*M a*Uᵀ) e * U := by
  apply trace_ext
  intro X
  have eq : (fun a => U*(Function.update M e X a)*Uᵀ) =
      Function.update (fun a => U*M a*Uᵀ) e (U*X*Uᵀ) := by
    funext a
    by_cases ha : a = e
    · subst a; simp
    · simp [ha]
  rw [← update,pull,eq, update, Matrix.mul_assoc (U*X), Matrix.mul_assoc U X,
    Matrix.trace_mul_comm U,Matrix.mul_assoc X]

end Holant.Framework.Bond
