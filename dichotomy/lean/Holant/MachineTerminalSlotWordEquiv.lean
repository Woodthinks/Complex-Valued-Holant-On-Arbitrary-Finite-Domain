import Holant.MachineTerminalExpandGauge
import Holant.MachineTerminalCanonicalSlots

/-! Slot embeddings and normalized readbacks commute with a word
equivalence that preserves real letters and has singleton padding. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
  {A : I → Type} {B : J → Type}
  [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (number : I ↪ J) (letter : ∀ i,A i ≃ B (number i))
  (word : Word A ≃ Word B)
  (coordinates : ∀ x i,word x (number i) = letter i (x i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (B j))

include coordinates padding in
omit [DecidableEq I] [Fintype J] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)] in
theorem slotWord_rest_equal (i : I) (x y : Word A) :
    (∀ t,t ≠ i → x t = y t) ↔
      ∀ t,t ≠ number i → word x t = word y t := by
  constructor
  · intro same t ti
    by_cases hit : ∃ r,number r = t
    · obtain ⟨r,rfl⟩ := hit
      have different : r ≠ i := fun h => ti (congrArg number h)
      rw [coordinates,coordinates,same r different]
    · have absent : ∀ r,number r ≠ t := by simpa using hit
      let _ := padding t absent
      exact Subsingleton.elim _ _
  · intro same t ti
    apply (letter t).injective
    rw [← coordinates,← coordinates]
    exact same (number t) (fun h => ti (number.injective h))

include coordinates padding in
omit [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] [(j : J) → Fintype (B j)] [∀ (j : J), Nonempty (B j)] in
theorem slotWord_embedding (i : I) :
    (slotEmbedding (A := B) (K := K) (number i)).submatrix
        (word.prodCongr word) ((letter i).prodCongr (letter i)) =
      slotEmbedding (A := A) (K := K) i := by
  ext ⟨x,y⟩ ⟨a,b⟩
  have rest := slotWord_rest_equal number letter word coordinates padding i x y
  simp only [slotEmbedding,binaryEmbedding,Matrix.submatrix_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.piSplitAt,Equiv.coe_fn_mk,id_eq,coordinates]
  have eqLetter : ((letter i (x i),letter i (y i)) = (letter i a,letter i b)) ↔
      (x i,y i) = (a,b) := by simp
  have eqRest : ((fun j : {j // j ≠ number i} => word x j.val) =
      fun j : {j // j ≠ number i} => word y j.val) ↔ ((fun j : {j // j ≠ i} => x j.val) = fun j : {j // j ≠ i} => y j.val) := by
    simpa only [funext_iff,Subtype.forall] using rest.symm
  simp only [eqLetter,eqRest]
  split <;> rfl

include letter word in
omit [∀ i,Nonempty (A i)] in
theorem slotWord_rest_card (i : I) : Fintype.card (Rest A i) = Fintype.card (Rest B (number i)) := by
  have left := Fintype.card_congr (Equiv.piSplitAt i A)
  have right := Fintype.card_congr (Equiv.piSplitAt (number i) B)
  have total := Fintype.card_congr word
  have slot := Fintype.card_congr (letter i)
  simp only [Fintype.card_prod] at left right
  have eq := left.symm.trans (total.trans right)
  rw [slot] at eq
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq

include coordinates padding in
omit [∀ (i : I), Nonempty (A i)] in
theorem slotWord_readback (i : I) :
    (slotReadback (A := B) (K := K) (number i)).submatrix
        ((letter i).prodCongr (letter i)) (word.prodCongr word) =
      slotReadback (A := A) (K := K) i := by
  ext x y
  have eq := congrArg (fun M => M y x)
    (slotWord_embedding (K := K) number letter word coordinates padding i)
  simp only [Matrix.submatrix_apply] at eq
  simp only [slotReadback,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.transpose_apply,
    slotWord_rest_card number letter word,eq]

variable {D : Type} [Fintype D] (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)

include coordinates padding in
omit [Fintype D] [∀ (i : I), Nonempty (A i)] in
/-- Reindexing the full coefficient word and retyping a physical slot
give the same two rectangular route matrices. -/
theorem slotWord_lift (i : I) :
    let U' := U.submatrix id word.symm
    let V' := V.submatrix word.symm id
    let f := (letter i).prodCongr (letter i)
    (stack U' V' * slotEmbedding (A := B) (number i)).submatrix id f =
      stack U V * slotEmbedding (A := A) i ∧
    (slotReadback (A := B) (number i) * stack V' U').submatrix f id =
      slotReadback (A := A) i * stack V U := by
  let U' := U.submatrix id word.symm
  let V' := V.submatrix word.symm id
  let f := (letter i).prodCongr (letter i)
  let w := word.prodCongr word
  have left : (stack U' V').submatrix (Equiv.refl (D × D)) w = stack U V := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp [U',V',w,stack,Matrix.submatrix_apply]
  have right : (stack V' U').submatrix w (Equiv.refl (D × D)) = stack V U := by
    ext ⟨x,y⟩ ⟨a,b⟩
    simp [U',V',w,stack,Matrix.submatrix_apply]
  constructor
  · change (stack U' V' * slotEmbedding (A := B) (number i)).submatrix (Equiv.refl (D × D)) f = _
    rw [← Matrix.submatrix_mul_equiv _ _ (Equiv.refl (D × D)) w f,left,
      slotWord_embedding number letter word coordinates padding]
  · change (slotReadback (A := B) (number i) * stack V' U').submatrix f (Equiv.refl (D × D)) = _
    rw [← Matrix.submatrix_mul_equiv _ _ f w (Equiv.refl (D × D)),right,
      slotWord_readback number letter word coordinates padding]

end Holant.Oracle.Chart.JointFrame
