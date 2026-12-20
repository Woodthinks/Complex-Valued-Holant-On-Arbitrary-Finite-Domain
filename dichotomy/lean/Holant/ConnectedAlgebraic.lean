import Holant.ConnectedTensor
import Holant.Whole

/-! Recovering the scalars of a disconnected minimum. If the tensor
product is algebraic, each entry of one factor times the entire other
factor is algebraic. A nonzero positive-degree cover of the latter
factor fixes the remaining scalar up to a root of an algebraic number. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Matrix Rank

variable {A B C D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem live_cover [Fintype B] [DecidableEq B] {V : Op B D}
    (hb : Balanced V) (hv : V ≠ 0) : ∃ b : Sheets B, 0 < b.n ∧ b.value V ≠ 0 := by
  by_contra! h
  have he (b : Sheets B) : b.value V = b.value (0 : Op B D) := by
    by_cases hn : 0 < b.n
    · rw [h b hn]
      simp [value_formula,hn.ne']
    · obtain ⟨n,w⟩ := b
      change ¬ 0 < n at hn
      have : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simp [value_formula]
  obtain ⟨u,hu⟩ := recover hb (U := 0) (by rw [(norm_zero (0 : Op B D)).mpr rfl]; exact norm_nonneg V) he
  exact hv (hu.symm.trans (by simp [turn]))

omit [DecidableEq D] in
theorem sheet_homogeneous [Fintype B] [DecidableEq B] (b : Sheets B) (z : ℂ) (V : Op B D) :
    b.value (z • V) = z ^ b.n * b.value V := by
  simp only [value_formula, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

omit [DecidableEq D] in
theorem sheet_algebraic [Fintype B] [DecidableEq B] (b : Sheets B) {V : Op B D}
    (h : Alg V) : IsAlgebraic ℚ (b.value V) := by
  rw [value_formula, ← mem_algebraicClosure_iff]
  exact sum_mem fun _ _ => prod_mem fun _ _ => mem_algebraicClosure_iff.mpr (h _ _)

omit [Fintype D] [DecidableEq D] in
private theorem cut_slice (e : C ≃ A ⊕ B) {U : Op A D} {V : Op B D}
    (h : Alg (cutTensor e U V)) (x y : A → D) : Alg (U x y • V) := by
  intro i j
  have hh := h (Sum.elim x i ∘ e) (Sum.elim y j ∘ e)
  simpa only [cutTensor, Matrix.of_apply, Function.comp_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul] using hh

theorem cut_alg_left [Fintype B] [DecidableEq B] (e : C ≃ A ⊕ B)
    {U : Op A D} {V : Op B D} (h : Alg (cutTensor e U V))
    (hb : Balanced V) (hv : V ≠ 0) (ha : ∀ b : Sheets B, IsAlgebraic ℚ (b.value V)) :
    Alg U := by
  obtain ⟨b,hn,hnz⟩ := live_cover hb hv
  intro x y
  have hs := sheet_algebraic b (cut_slice e h x y)
  rw [sheet_homogeneous] at hs
  apply IsAlgebraic.of_pow hn
  rw [← mul_div_cancel_right₀ (U x y ^ b.n) hnz, ← mem_algebraicClosure_iff]
  exact div_mem (mem_algebraicClosure_iff.mpr hs) (mem_algebraicClosure_iff.mpr (ha b))

theorem Representative.turned {G : Instance F} (R : Representative G)
    (u : Compact (Color G) D) (ha : Alg (turn u R.val)) :
    ∃ T : Representative G, T.val = turn u R.val := by
  refine ⟨⟨_,turn_in_closure R.limit u,turn_balanced R.balanced u,ha,?_⟩,rfl⟩
  rw [norm_turn]
  exact R.minimal

end Holant.Many
