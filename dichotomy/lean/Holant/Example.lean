import Holant.Bouquet
import Holant.Orders

/-! One witness in three parts of the paper: the structural column,
the failure of the ordered marginal test, and the non-torsion spectrum. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Holant.Directed Structure Orders

def ordered (x : Fin 4 → Bool) : ℂ := T (x ∘ order.symm)

theorem small {x : Fin 4 → Bool} (i : Fin 4) (h : x i = false) :
    ordered x = 0 ∨ ordered x = 1 := by
  have he : ordered x = if x 0 = x 2 ∧ x 1 = x 3 then table (x 0) (x 1) else 0 := rfl
  rw [he]
  by_cases e : x 0 = x 2 ∧ x 1 = x 3
  · right
    rw [ite_eq_left e]
    fin_cases i
    · change x 0 = false at h; simp [table,h]
    · change x 1 = false at h; simp [table,h]
    · change x 2 = false at h; simp [table,e.1,h]
    · change x 3 = false at h; simp [table,e.2,h]
  · exact .inl (ite_eq_right e)

theorem indecomposable : Indecomposable ordered := by
  have h₀ : ordered (fun _ => false) = 1 := rfl
  have h₁ : ordered (fun _ => true) = 2 := rfl
  refine ⟨fun e => ?_, ?_⟩
  · rw [e] at h₀
    exact zero_ne_one h₀
  intro s hs hs' h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin 4)).card by simpa)
  have hminor := (splits_iff_minors _ _).mp h (fun _ => false) (fun _ => true)
  have ha := small (x := mix s (fun _ => false) (fun _ => true)) i (by simp [mix,hi])
  have hb := small (x := mix s (fun _ => true) (fun _ => false)) j (by simp [mix,hj])
  rw [h₀,h₁] at hminor
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] at hminor <;>
    norm_num at hminor

theorem column_Q : InColumn language .Q := by
  let i : Fin language.count := ⟨0, Nat.zero_lt_succ _⟩
  refine ⟨inputDiagram language (fun _ : Unit => i) (singleOrder language i), ?_⟩
  have h := single_eval language i
  exact h.symm ▸ (show Indecomposable (language.entry i) from indecomposable)

def A : Matrix Port Port ℂ :=
  Matrix.of fun r s => T (Cover.args r.1 r.2 s.2 s.1)

def squares (p : Port) : ℂ := if p.1 && p.2 then 4 else 1

theorem square : A^2 = Matrix.diagonal squares := by
  rw [pow_two]
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [A,T,table,squares,Matrix.diagonal_apply,Cover.args,Fintype.sum_bool]

theorem trace_even (m : ℕ) : (A^(2*m)).trace = 3 + (4 : ℂ)^m := by
  rw [pow_mul, square, Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp [squares]
  ring

theorem gap_even (m : ℕ) :
    Spectrum.traceGap A (2*m) = 3 * (4 : ℂ)^m * ((4 : ℂ)^m - 1)^2 := by
  unfold Spectrum.traceGap
  rw [show 3 * (2 * m) = 2 * (m * 3) by omega,
    show 2 * (2 * m) = 2 * (m * 2) by omega,
    trace_even,trace_even,trace_even,pow_mul,pow_mul]
  ring

theorem simultaneous :
    ∃ G : Gadget language, ¬PassesBase G.eval ∧
    ∃ x ∈ (transfer G).charpoly.roots, ∃ y ∈ (transfer G).charpoly.roots,
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℕ, 0 < k → (x / y)^k ≠ 1 := by
  obtain ⟨G,h⟩ := realized
  have he : transfer G = A := by unfold transfer; rw [h]; rfl
  let m := commonExponent language
  have hm : 0 < m := commonExponent_pos language
  have h₄ : (4 : ℂ)^m ≠ 1 := by
    exact_mod_cast (Nat.one_lt_pow hm.ne' (show 1 < 4 by decide)).ne'
  have hn : Spectrum.traceGap (transfer G) (2*m) ≠ 0 := by
    rw [he, gap_even]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (sub_ne_zero.mpr h₄))
  obtain ⟨x,hx,y,hy,hxn,hyn,hne⟩ :=
    Spectrum.exists_root_ratio_ne_one _ _ (by omega) hn
  refine ⟨G,h.symm ▸ fails_base, x,hx,y,hy,hxn,hyn, ?_⟩
  intro k hk ht
  have ht' : (x/y)^m = 1 := transfer_ratio_pow G hx hy ⟨k,hk,ht⟩
  apply hne
  rw [mul_comm, pow_mul, ht', one_pow]

end Holant.Bouquet
