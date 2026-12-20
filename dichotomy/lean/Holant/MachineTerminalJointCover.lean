import Holant.MachineTerminalJointWordRead

/-! Each selected sector carrier is covered by the joint-word digits
read from that same head and sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Oracle.Book Matrix
open scoped Classical

variable {H D I X : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q) (r : H → X) (j : H → Fin b)
  (live : ∀ h,P (r h) (j h) ≠ 0)

def carrierWord (a : ∀ h,SectorCarrier (A.sectors.size (r h) (j h)))
    (h : H) : Σ t : Shape I d,ShapeWord t :=
  ⟨(A.books (j h)).shape ⟨r h,live h⟩,
    ((A.books (j h)).letters ⟨r h,live h⟩) (a h)⟩

omit [Nonempty D] in
theorem carrierWord_shape (a : ∀ h,SectorCarrier (A.sectors.size (r h) (j h))) (h : H) :
    (A.books (j h)).shape ⟨r h,live h⟩ = (A.carrierWord r j live a h).1 := rfl

theorem dynamicDigit_carrierWord (a : ∀ h,SectorCarrier (A.sectors.size (r h) (j h))) (h : H) :
    A.dynamicDigit r j live (A.carrierWord r j live a) (A.carrierWord_shape r j live a) h =
      A.sectors.padLetter (r h) (j h) (a h) := by
  let state := (⟨r h,live h⟩ : Book.Active (fun x => P x (j h)))
  let t := (A.books (j h)).shape state
  let z := ((A.books (j h)).letters state) (a h)
  have eq := A.requestedDigit_carrier (fun _ : Unit => r h) (j h)
    (fun _ => live h) t (fun _ => rfl) (fun _ => z) ()
  exact eq.trans (congrArg (A.sectors.padLetter (r h) (j h))
    (((A.books (j h)).letters state).symm_apply_apply (a h)))

end Holant.Oracle.Chart.JointFrame.Aligned
