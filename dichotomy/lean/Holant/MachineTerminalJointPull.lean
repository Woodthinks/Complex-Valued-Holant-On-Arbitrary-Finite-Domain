import Holant.MachineTerminalJointAlignment

/-! Pull a single recovered joint frame back to an input query without
choosing a second numerical basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle
open scoped Classical

variable {D I X Y : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {J : X → Type} [∀ x,Field (J x)] {e : Index J}
  {P : ∀ x,Matrix D D (J x)} {Q : ∀ x,I → Matrix (D × D) (D × D) (J x)}

def Book.pull (B : Book d enc e P Q) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Book d code (e.pull r) (fun y => P (r y)) (fun y => Q (r y)) where
  shape y := B.shape (r y)
  known := B.known.read r hr
  U y := B.U (r y)
  V y := B.V (r y)
  fit y := B.fit (r y)
  left s := (B.left s).read (fun y : {y // B.shape (r y) = s} => ⟨r y.val,y.property⟩)
    (hr.read Subtype.val (.identity _))
  right s := (B.right s).read (fun y : {y // B.shape (r y) = s} => ⟨r y.val,y.property⟩)
    (hr.read Subtype.val (.identity _))

variable {R : ∀ x,Fin b → Matrix D D (J x)}
  {T : ∀ x,Fin b → I → Matrix (D × D) (D × D) (J x)}

def Aligned.pull (A : Aligned d enc e R T) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Aligned d code (e.pull r) (fun y => R (r y)) (fun y => T (r y)) where
  active j := (A.active j).read r hr
  books j := (A.books j).pull (fun y : Book.Active (fun y => R (r y) j) => ⟨r y.val,y.property⟩)
    (hr.read Subtype.val (.identity _))

/-- Pullback retains the same sector frames and therefore the same
physical coordinate numbers. -/
theorem Aligned.pull_sectors (A : Aligned d enc e R T) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    (A.pull r hr).sectors = A.sectors.read r hr := by
  rfl

end Holant.Oracle.Chart.JointFrame
