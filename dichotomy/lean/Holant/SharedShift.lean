import Holant.SharedSpace

/-! Commuting actions on disjoint coordinates and matched Hermitian actions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable (A : Bundle B s X) (J : Bundle B t Y) (f : Config B → ℂ)

omit [Fintype X] [∀ i, Nonempty (B i)] in
theorem slot_smul (M : Op X) (c : ℂ) :
    slot A M (c • f) = c • slot A M f := by
  funext a
  simp [slot,Finset.mul_sum,mul_left_comm]

omit [Fintype X] [∀ i, Nonempty (B i)] in
theorem slot_zero (M : Op X) : slot A M 0 = 0 := by
  ext
  simp [slot]

theorem slot_one [DecidableEq X] : slot A 1 f = f := by
  apply unfold_injective A (view B sᶜ) rfl
  dsimp only
  rw [unfold_slot,Matrix.one_mul]

omit [Fintype Y] in
theorem slot_complement (h : Disjoint s t) (N : Op Y) :
    ∃ M : Op (Slice B sᶜ), (∀ f : Config B → ℂ, slot (view B sᶜ) M f = slot J N f) ∧
      (N.IsHermitian → M.IsHermitian) := by
  let W := view B (sᶜ \ t)
  let T := J.pair W (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) (u := sᶜ) (by
    have he : t ⊆ sᶜ := by intro i hi; exact mem_compl.mpr (disjoint_right.mp h hi)
    exact (union_sdiff_of_subset he).symm)
  let e := (view B sᶜ).equiv T
  refine ⟨(N ⊗ₖ (1 : Op (Slice B (sᶜ \ t)))).submatrix e e,fun z => ?_,fun hn => ?_⟩
  · rw [slot_reindex]
    exact slot_left _ _ _ _ _ _
  apply Matrix.IsHermitian.submatrix
  rw [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,hn.eq,Matrix.conjTranspose_one]

omit [Fintype Y] in
theorem slot_commute (h : Disjoint s t) (M : Op X) (N : Op Y) :
    slot A M (slot J N f) = slot J N (slot A M f) := by
  obtain ⟨T,e,_⟩ := slot_complement J h N
  rw [← e,← e]
  apply unfold_injective A (view B sᶜ) rfl
  dsimp only
  rw [unfold_slot,opposite_slot,opposite_slot,unfold_slot,Matrix.mul_assoc]

omit [Fintype Y] in
theorem slot_central (h : Disjoint s t) {M : Op X} {N : Op Y}
    (hm : M.IsHermitian) (hn : N.IsHermitian) (he : slot A M f = slot J N f) :
    Commute M (reduced f A) := by
  obtain ⟨T,e,ht⟩ := slot_complement J h N
  let W := view B sᶜ
  let R := unfoldAt f A W rfl
  have hr : M * R = R * Tᵀ := by
    rw [← e] at he
    unfold R W
    rw [← unfold_slot,he,opposite_slot]
  have hd := congrArg Matrix.conjTranspose hr
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hm.eq,(ht hn).transpose.eq] at hd
  change M * (R * Rᴴ) = R * Rᴴ * M
  rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc,← hd,Matrix.mul_assoc]

end Holant.Pauli.Change
