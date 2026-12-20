import Holant.MachineTerminalJointLetters
import Holant.MachineTerminalJointAlignment

/-! A padded row and column indexed by a branch word are the two
entries of the unpadded shape frame at its transported word. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x, Field (J x)] {e : Index J}
  {P : ∀ x, Fin b → Matrix D D (J x)} {Q : ∀ x, Fin b → I → Matrix (D × D) (D × D) (J x)}
  (A : Aligned d enc e P Q)

theorem branch_padded_entries (x : X) (i j : Fin b) (same : i = j)
    (hi : P x i ≠ 0) (hj : P x j ≠ 0)
    (s : Shape I d) (si : (A.books i).shape ⟨x,hi⟩ = s) (sj : (A.books j).shape ⟨x,hj⟩ = s)
    (z : ShapeWord s) (a : D) :
    let k := (A.books j).wordLetter s ⟨⟨x,hj⟩,sj⟩ z
    let digit := (Equiv.cast (congrArg ShapeWord si)).symm z
    A.sectors.paddedU x j a k = (A.books i).U ⟨x,hi⟩ a digit ∧
    A.sectors.paddedV x j k a = (A.books i).V ⟨x,hi⟩ digit a := by
  subst j
  subst s
  dsimp only
  let u : Book.Active (fun x => P x i) := ⟨x,hi⟩
  let e := (A.books i).letters u
  rw [Book.wordLetter_eq]
  change A.sectors.paddedU x i a (A.sectors.padLetter x i (e.symm z)) =
      (A.books i).U u a z ∧
    A.sectors.paddedV x i (A.sectors.padLetter x i (e.symm z)) a = (A.books i).V u z a
  erw [A.sectors.paddedU_entry x i a (e.symm z),A.sectors.paddedV_entry x i a (e.symm z)]
  change (A.books i).U u a (e (e.symm z)) = _ ∧ (A.books i).V u (e (e.symm z)) a = _
  rw [e.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Holant.Oracle.Chart.JointFrame.Aligned
