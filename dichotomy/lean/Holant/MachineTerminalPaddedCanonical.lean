import Holant.MachineTerminalPaddedWord
import Holant.MachineTerminalCasimirStandard

/-! The canonical slot trace is unchanged when genuine geometric
slots are renumbered and inactive one-point padding is inserted. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {d : ℕ} {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)

local notation "s" => (paddedShape number (nativeSize bound))
local notation "e" => (paddedWordEquiv number bound)

omit [DecidableEq I] in
theorem paddedWord_rest_equal (i : I) (x y : Word A) :
    (∀ j : {j : Fin d // j ≠ number i},e x j.val = e y j.val) ↔
      (∀ k : {k : I // k ≠ i},x k.val = y k.val) := by
  constructor
  · intro equal k
    have distinct : number k.val ≠ number i := fun h => k.property (number.injective h)
    have h := equal ⟨number k.val,distinct⟩
    rw [show e x (number k.val) = paddedLetter number bound k.val (x k.val) from
        nativeToPadded_at number bound x k.val,
      show e y (number k.val) = paddedLetter number bound k.val (y k.val) from
        nativeToPadded_at number bound y k.val] at h
    exact (paddedLetter number bound k.val).injective h
  · rintro equal ⟨j,hj⟩
    change nativeToPadded number bound x j = nativeToPadded number bound y j
    by_cases present : ∃ k,number k = j
    · obtain ⟨k,hk⟩ := present
      have distinct : k ≠ i := fun h => hj (by rw [← hk,h])
      subst j
      simp only [nativeToPadded_at]
      exact congrArg (paddedLetter number bound k) (equal ⟨k,distinct⟩)
    · have missing : ∀ k,number k ≠ j := by simpa using present
      apply Fin.ext
      rw [nativeToPadded_absent number bound x j missing,
        nativeToPadded_absent number bound y j missing]

theorem paddedWord_rest_card (i : I) :
    Fintype.card (Rest A i) = Fintype.card (Rest (ShapeLetter s) (number i)) := by
  have all := Fintype.card_congr e
  have left := Fintype.card_congr (Equiv.piSplitAt i A)
  have right := Fintype.card_congr (Equiv.piSplitAt (number i) (ShapeLetter s))
  have letter := Fintype.card_congr (paddedLetter number bound i)
  simp only [Fintype.card_prod] at left right
  have pos : 0 < Fintype.card (A i) := Fintype.card_pos
  nlinarith

/-- The two matrices are related by the same product-word equivalence
that is used to read all of the physical coefficients. -/
theorem canonicalSlot_padded (i : I) :
    (canonicalSlot (A:=ShapeLetter s) (K:=K) (number i)).submatrix
        (Equiv.prodCongr e e) (Equiv.prodCongr e e) = canonicalSlot (A:=A) (K:=K) i := by
  rw [canonicalSlot_standard,canonicalSlot_standard]
  ext ⟨a,b⟩ ⟨c,d'⟩
  simp only [Matrix.submatrix_apply,standardProjector,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.piSplitAt,Equiv.coe_fn_mk,show Fintype.card (Rest (ShapeLetter s) (number i)) =
      Fintype.card (Rest A i) from (paddedWord_rest_card number bound i).symm]
  simp only [show ∀ x,e x (number i) = paddedLetter number bound i (x i) from
    fun x => nativeToPadded_at number bound x i,
    (paddedLetter number bound i).injective.eq_iff]
  have ab : (fun j : {j : Fin d // j ≠ number i} => e a j.val) =
      (fun j : {j : Fin d // j ≠ number i} => e b j.val) ↔
      (fun j : {j : I // j ≠ i} => a j.val) = (fun j : {j : I // j ≠ i} => b j.val) := by
    simpa only [funext_iff] using paddedWord_rest_equal number bound i a b
  have cd : (fun j : {j : Fin d // j ≠ number i} => e c j.val) =
      (fun j : {j : Fin d // j ≠ number i} => e d' j.val) ↔
      (fun j : {j : I // j ≠ i} => c j.val) = (fun j : {j : I // j ≠ i} => d' j.val) := by
    simpa only [funext_iff] using paddedWord_rest_equal number bound i c d'
  simp only [ab,cd]

end Holant.Oracle.Chart.JointFrame
