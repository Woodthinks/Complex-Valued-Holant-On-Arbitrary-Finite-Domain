import Holant.MachineTerminalJointCover

/-! A searched word selects one sector letter at each incidence, and all its slot digits are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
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


theorem dynamic_carrier_digits (z : H → Σ t : Shape I d,ShapeWord t)
    (shape : ∀ h,(A.books (j h)).shape ⟨r h,live h⟩ = (z h).1) :
    ∃ a : ∀ h,SectorCarrier (A.sectors.size (r h) (j h)),
      (∀ h,A.dynamicDigit r j live z shape h = A.sectors.padLetter (r h) (j h) (a h)) ∧
      ∀ h i,(((A.books (j h)).letters ⟨r h,live h⟩ (a h)) i).val = ((z h).2 i).val := by
  have point (h : H) (w : Σ t : Shape I d,ShapeWord t)
      (hw : (A.books (j h)).shape ⟨r h,live h⟩ = w.1) :
      ∃ x : SectorCarrier (A.sectors.size (r h) (j h)),
        (⟨(A.books (j h)).shape ⟨r h,live h⟩,(A.books (j h)).letters ⟨r h,live h⟩ x⟩ :
          Σ t : Shape I d,ShapeWord t) = w := by
    rcases w with ⟨s,p⟩
    change _ = s at hw
    subst s
    obtain ⟨x,hx⟩ := ((A.books (j h)).letters ⟨r h,live h⟩).surjective p
    exact ⟨x,congrArg (Sigma.mk _) hx⟩
  choose a read using fun h => point h (z h) (shape h)
  have eq : A.carrierWord r j live a = z := funext read
  subst z
  exact ⟨a,A.dynamicDigit_carrierWord r j live a,fun _ _ => rfl⟩

end Holant.Oracle.Chart.JointFrame.Aligned
