import Holant.MachineRegisteredSeedJoint

/-! Fixed-frame coordinates survive padding and the numerical numbering
of each sector. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I] {d b : ℕ}
  {enc : X → Oracle.Word} {J R : X → Type}
  [∀ x,Field (J x)] [∀ x,Field (R x)] [∀ x,Algebra (J x) (R x)]
  {e : Index J} {l : Index R}
  {P : ∀ x,Fin b → Matrix D D (J x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (J x)}
  (A : Aligned d enc e P Q)

variable {n : X → ℕ} (h : A.FixedOver n)

include h

theorem FixedOver.sectorU (x : X) (j : Fin b) (a : D) (i : SectorCarrier (A.sectors.size x j)) :
    (A.sectors.U x j a i) ^ n x = A.sectors.U x j a i := by
  let y : Book.Active (fun x => P x j) := ⟨x,Book.active_of_letter (P := fun x => P x j) x i⟩
  exact (h j y).1 a ((A.books j).letters y i)

theorem FixedOver.sectorV (x : X) (j : Fin b) (a : D) (i : SectorCarrier (A.sectors.size x j)) :
    (A.sectors.V x j i a) ^ n x = A.sectors.V x j i a := by
  let y : Book.Active (fun x => P x j) := ⟨x,Book.active_of_letter (P := fun x => P x j) x i⟩
  exact (h j y).2 ((A.books j).letters y i) a

theorem FixedOver.paddedU (x : X) (j : Fin b) (a : D) (i : Fin (Fintype.card D)) (pos : 0 < n x) :
    (A.sectors.paddedU x j a i) ^ n x = A.sectors.paddedU x j a i := by
  unfold SectorFrames.paddedU
  split
  · exact h.sectorU A x j a _
  · exact zero_pow pos.ne'

theorem FixedOver.paddedV (x : X) (j : Fin b) (a : D) (i : Fin (Fintype.card D)) (pos : 0 < n x) :
    (A.sectors.paddedV x j i a) ^ n x = A.sectors.paddedV x j i a := by
  unfold SectorFrames.paddedV
  split
  · exact h.sectorV A x j a _
  · exact zero_pow pos.ne'

end Holant.Oracle.Chart.JointFrame.Aligned
