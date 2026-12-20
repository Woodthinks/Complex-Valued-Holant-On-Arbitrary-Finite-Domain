import Holant.MachineTerminalJointSystem

/-! Number the actual geometric slots and give every unused number the
unique dimension-one placeholder used by the joint chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open scoped Classical

variable {I : Type} [Fintype I] {d : ℕ}
  (number : I ↪ Fin d) (size : I → Fin (d + 1))

def paddedShape (i : Fin d) : Fin (d + 1) :=
  if h : ∃ k,number k = i then size h.choose else ⟨0,Nat.zero_lt_succ _⟩

theorem paddedShape_at (i : I) : paddedShape number size (number i) = size i := by
  have h : ∃ k,number k = number i := ⟨i,rfl⟩
  have same : h.choose = i := number.injective h.choose_spec
  simp only [paddedShape,dite_eq_left h,same]

theorem paddedShape_absent (i : Fin d) (h : ∀ k,number k ≠ i) :
    paddedShape number size i = ⟨0,Nat.zero_lt_succ _⟩ := by
  simp [paddedShape,h]

/-- Padding contributes multiplicative units to the sector dimension. -/
theorem paddedShape_card (positive : ∀ i,0 < (size i).val) :
    Fintype.card (ShapeWord (paddedShape number size)) = ∏ i,(size i).val := by
  let present (j : Fin d) := ∃ i,number i = j
  let f (j : Fin d) := max 1 ((paddedShape number size j).val)
  let index : I ≃ {j : Fin d // present j} := Equiv.ofBijective
    (fun i => ⟨number i,⟨i,rfl⟩⟩) ⟨fun i j h => number.injective (congrArg Subtype.val h),
      fun j => by obtain ⟨i,hi⟩ := j.property; exact ⟨i,Subtype.ext hi⟩⟩
  have missing : (∏ j : {j : Fin d // ¬present j},f j.val) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    have h : ∀ i,number i ≠ j.val := by simpa [present] using j.property
    simp [f,paddedShape_absent number size j.val h]
  have kept : (∏ j : {j : Fin d // present j},f j.val) = ∏ i,(size i).val := by
    symm
    apply Fintype.prod_equiv index
    intro i
    symm
    change max 1 ((paddedShape number size (number i)).val) = (size i).val
    rw [paddedShape_at]
    exact max_eq_right (positive i)
  simp only [ShapeWord,Word,ShapeLetter,Fintype.card_pi,Fintype.card_fin]
  calc
    _ = (∏ j : {j : Fin d // present j},f j.val) *
        (∏ j : {j : Fin d // ¬present j},f j.val) :=
      (Fintype.prod_subtype_mul_prod_subtype present f).symm
    _ = _ := by rw [missing,mul_one,kept]

end Holant.Oracle.Chart.JointFrame
