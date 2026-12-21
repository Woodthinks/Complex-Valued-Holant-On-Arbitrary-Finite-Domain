import Framework.Sample

/-! Recovery of a joint evaluation from a single weighted oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Separation
open Matrix Module

variable {I C G : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

abbrev Block (d : I → ℕ) := (i : I) → Matrix (Fin (d i)) (Fin (d i)) ℂ

def selector (d : I → ℕ) (i : I) : Block d := fun j => if j=i then 1 else 0

def observable (Z : I → G → ℂ) (c : I → ℂ) (g : G) := ∑ i, c i * Z i g

/-- The hypotheses refer to concrete diagrams, not to an oracle for
formal sums. Each insertion is a single query in the original problem. -/
structure Separates (Z : I → G → ℂ) (X : C → Block d) (B : G → Block d)
    (insert : C → G → G) : Prop where
  cut : ∀ i g, Z i g = trace (B g i)
  insertion : ∀ i g a, Z i (insert a g) = trace (X a i * B g i)
  span : ∀ i, selector d i ∈ Submodule.span ℂ (Set.range X)

variable {Z : I → G → ℂ} {X : C → Block d} {B : G → Block d} {insert : C → G → G}

/-- A uniform list of at most ∑ dᵢ² queries recovers every weighted
coordinate. The list depends on the fixed models alone. -/
theorem Separates.recovery (h : Separates Z X B insert) :
    ∃ n ≤ ∑ i, d i ^ 2, ∃ (a : Fin n → C) (w : I → Fin n → ℂ),
      ∀ (c : I → ℂ) (g : G) (i : I),
        ∑ k, w i k * observable Z c (insert (a k) g) = c i * Z i g := by
  obtain ⟨n,hn,a,_,ha⟩ := sample X
  choose w hw using fun i => ha _ (h.span i)
  refine ⟨n,by simpa [Block,finrank_pi_fintype,finrank_matrix,sq] using hn,a,w,?_⟩
  intro c g i
  have local_eq (j : I) :
      (∑ k, w i k * Z j (insert (a k) g)) = if j = i then Z j g else 0 := by
    have z := congrArg (fun M : Block d => trace (M j * B g j)) (hw i)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul,selector] at z
    simp only [h.insertion,z]
    split
    · rw [one_mul,h.cut]
    · rw [zero_mul,trace_zero]
  unfold observable
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, c j * ∑ k, w i k * Z j (insert (a k) g) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = c i * Z i g := by simp [local_eq, mul_ite]

theorem Separates.independent (h : Separates Z X B insert)
    (live : ∀ i, ∃ g, Z i g ≠ 0) : LinearIndependent ℂ Z := by
  obtain ⟨_,_,a,w,eq⟩ := h.recovery
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hzero (g : G) : observable Z c g = 0 := by
    simpa [observable,Finset.sum_apply] using congrFun hc g
  obtain ⟨g,hg⟩ := live i
  have he := eq c g i
  simp only [hzero,mul_zero,Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hg

theorem Separates.decode (h : Separates Z X B insert) (c : I → ℂ) (i : I) (hc : c i ≠ 0) :
    ∃ n ≤ ∑ j, d j ^ 2, ∃ (a : Fin n → C) (w : Fin n → ℂ),
      ∀ g, Z i g = ∑ k, w k * observable Z c (insert (a k) g) := by
  obtain ⟨n,b,a,w,eq⟩ := h.recovery
  refine ⟨n,b,a,fun k => (c i)⁻¹ * w i k,fun g => ?_⟩
  simp only [mul_assoc,← Finset.mul_sum,eq,inv_mul_cancel_left₀ hc]

omit [DecidableEq I] in
theorem exact_support (Z : I → G → ℂ) (c : I → ℂ) (g : G) :
    observable Z c g = ∑ i ∈ Finset.univ.filter (fun i => c i ≠ 0), c i * Z i g := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  simp only [Finset.mem_filter,hi,true_and,not_not] at hn
  simp [hn]

omit [DecidableEq I] in
/-- Strict descent for every proper decomposition, including several
copies of a single summand. -/
theorem strict_descent (D : ℕ) (m d : I → ℕ) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (b : (∑ i, m i * d i) ≤ D) (i : I)
    (proper : (∑ j, m j * d j) < D ∨ 1 < m i ∨ ∃ j, j ≠ i) :
    d i < D := by
  have he := (Finset.single_le_sum (f := fun j => m j * d j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hi := Nat.le_mul_of_pos_left (d i) (hm i)
  rcases proper with h|h|⟨j,hj⟩
  · exact lt_of_le_of_lt (hi.trans he) h
  · exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right h (hd i)) (he.trans b)
  · have g : m i * d i < ∑ j, m j * d j := by
      exact Finset.single_lt_sum (f := fun k => m k * d k) hj (Finset.mem_univ i) (Finset.mem_univ j)
        (Nat.mul_pos (hm j) (hd j)) (fun _ _ _ => Nat.zero_le _)
    exact lt_of_le_of_lt hi (lt_of_lt_of_le g b)

end Holant.Framework.Separation
