import Holant.MachineTerminalJointCover

/-! A dynamic searched tensor word names the very same sector carrier
used by the coefficient reader. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Matrix
open scoped Classical

variable {D I X Y : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q)

theorem carrierWord_digit (r : Y → X) (j : Y → Fin b) (live : ∀ y,P (r y) (j y) ≠ 0)
    (z : ∀ y,SectorCarrier (A.sectors.size (r y) (j y))) (y : Y) :
    A.dynamicDigit r j live (A.carrierWord r j live z) (fun _ => rfl) y =
      A.sectors.padLetter (r y) (j y) (z y) := by
  exact A.dynamicDigit_carrierWord r j live z y

/-- The caller supplies the known dependent word by reading its finite
shape and each of its bounded slot digits. -/
theorem read_carrierLetter (r : Y → X) (j : Y → Fin b) (live : ∀ y,P (r y) (j y) ≠ 0)
    (z : ∀ y,SectorCarrier (A.sectors.size (r y) (j y)))
    (hr : Computes code (fun y => enc (r y))) (hj : Tests code j)
    (word : Tests code (A.carrierWord r j live z)) :
    Oracle.Book.Read code (fun _ => Oracle.Book.fixed (Fin (Fintype.card D)))
      (fun y => A.sectors.padLetter (r y) (j y) (z y)) := by
  exact (A.read_dynamicDigit r j live (A.carrierWord r j live z) (fun _ => rfl) hr hj word).cong
    (A.carrierWord_digit r j live z)

theorem read_carrierLetter_of_digits (r : Y → X) (j : Y → Fin b)
    (live : ∀ y,P (r y) (j y) ≠ 0)
    (z : ∀ y,SectorCarrier (A.sectors.size (r y) (j y)))
    (hr : Computes code (fun y => enc (r y))) (hj : Tests code j)
    (shape : Tests code (fun y => A.selectedShape (r y) (j y) (live y)))
    (digit : ∀ i,Counts code (fun y => ((A.books (j y)).letters ⟨r y,live y⟩ (z y) i).val)) :
    Oracle.Book.Read code (fun _ => Oracle.Book.fixed (Fin (Fintype.card D)))
      (fun y => A.sectors.padLetter (r y) (j y) (z y)) := by
  apply A.read_carrierLetter r j live z hr hj
  exact known_shapeWord _ (fun y => (A.books (j y)).letters ⟨r y,live y⟩ (z y)) shape digit

end Holant.Oracle.Chart.JointFrame.Aligned
