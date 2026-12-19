import Holant.SharedAction

/-! Identifying the action on a subbundle inside a larger unfolding. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

variable (A : Bundle B s X) (J : Bundle B t Y) (f : Config B → ℂ)

omit [Fintype X] [Fintype Y] [∀ i, Nonempty (B i)] in
theorem slot_reindex (A' : Bundle B s Y) (M : Op Y) :
    slot A (M.submatrix (A.equiv A') (A.equiv A')) f = slot A' M f := by
  funext a
  simp only [slot,kernel,Matrix.submatrix_apply,A.equiv_read]

omit [Fintype X] [Fintype Y] [∀ i, Nonempty (B i)] in
theorem slot_left [DecidableEq Y] (h : Disjoint s t) (hu : u = s ∪ t) (M : Op X) :
    slot (A.pair J h hu) (M ⊗ₖ (1 : Op Y)) f = slot A M f := by
  funext a
  refine sum_congr rfl fun b _ => congrArg (· * f b) ?_
  have e : (∀ i ∈ sᶜ, a i = b i) ↔ (∀ i ∈ uᶜ, a i = b i) ∧ J.read a = J.read b := by
    rw [J.eq,hu]
    constructor
    · intro he
      exact ⟨fun i hi => he i (mem_compl.mpr fun h' => mem_compl.mp hi (mem_union.mpr (.inl h'))),
        fun i hi => he i (mem_compl.mpr (disjoint_right.mp h hi))⟩
    rintro ⟨hr,ht⟩ i hi
    by_cases hj : i ∈ t
    · exact ht i hj
    exact hr i (by simp [mem_compl.mp hi,hj])
  simp only [kernel,pair,Matrix.kronecker_apply,Matrix.one_apply,e]
  split_ifs <;> simp_all

omit [Fintype X] [Fintype Y] [∀ i, Nonempty (B i)] in
theorem slot_right [DecidableEq X] (h : Disjoint s t) (hu : u = s ∪ t) (M : Op Y) :
    slot (A.pair J h hu) ((1 : Op X) ⊗ₖ M) f = slot J M f := by
  have e : u = t ∪ s := hu.trans (union_comm _ _)
  refine Eq.trans ?_ (slot_left J A f h.symm e M)
  funext a
  simp only [slot,kernel,pair,Matrix.kronecker_apply,mul_comm]

theorem slot_mul (M N : Op X) :
    slot A (M * N) f = slot A M (slot A N f) := by
  apply unfold_injective A (view B sᶜ) rfl
  dsimp only
  rw [unfold_slot,unfold_slot,unfold_slot,Matrix.mul_assoc]

theorem slot_cancel (M N : Op X) (h : M * reduced f A = N * reduced f A) :
    slot A M f = slot A N f := by
  let T := unfoldAt f A (view B sᶜ) rfl
  have he : (M - N) * (T * Tᴴ) = 0 := (Matrix.sub_mul _ _ _).trans (sub_eq_zero.mpr h)
  have h0 : (M - N) * T = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (M - N),he,Matrix.zero_mul]
  apply unfold_injective A (view B sᶜ) rfl
  dsimp only
  rw [unfold_slot,unfold_slot]
  rw [Matrix.sub_mul] at h0
  exact sub_eq_zero.mp h0

end Holant.Pauli.Change
