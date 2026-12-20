import Holant.MachineTerminalJointAlignment
import Holant.MachineTerminalSlotMap

/-! Scalar extension keeps the original joint slots and basis matrices.
The two matrix readers are transported using the same active predicate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {D I X Y : Type} [Fintype D] [Fintype I] [DecidableEq I] {d b : ℕ}
  {K L : Type} [Field K] [Field L]

theorem Fits.extendShape {s : Shape I d}
    {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
    {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}
    (h : Fits P Q (shapeSlot s) U V) (φ : K →+* L) :
    Fits (P.map φ) (fun i => (Q i).map φ) (shapeSlot s) (U.map φ) (V.map φ) := by
  constructor
  · rw [← Matrix.map_mul,h.project]
  · rw [← Matrix.map_mul,h.inverse]
    exact map_one (φ.mapMatrix (m := ShapeWord s))
  · intro i
    rw [h.slots i,Matrix.map_mul,Matrix.map_mul,stack_map,stack_map,shape_map]

variable {enc : X → Oracle.Word} {J : X → Type} [∀ x,Field (J x)] {e : Index J}
  {P : ∀ x, Matrix D D (J x)} {Q : ∀ x,I → Matrix (D × D) (D × D) (J x)}

/-- Reindex active inputs and then extend their selected matrices. -/
def Book.baseChange (A : Book d enc e P Q) (r : Y → X)
    {R : Y → Type} [∀ y,Field (R y)] [∀ y,Algebra (J (r y)) (R y)] {l : Index R}
    (ext : Extension.Indexed (fun y => enc (r y)) (e.pull r) l) :
    Book d (fun y => enc (r y)) l
      (fun y => (P (r y)).map (algebraMap (J (r y)) (R y)))
      (fun y i => (Q (r y) i).map (algebraMap (J (r y)) (R y))) where
  shape y := A.shape (r y)
  known := A.known.read r (.identity _)
  U y := (A.U (r y)).map (algebraMap (J (r y)) (R y))
  V y := (A.V (r y)).map (algebraMap (J (r y)) (R y))
  fit y := (A.fit (r y)).extendShape _
  left s := by
    let t := fun y : {y // A.shape (r y) = s} => (⟨r y.val,y.property⟩ : {x // A.shape x = s})
    intro i j
    have a := ((A.left s).read t (.identity _)) i j
    exact ext.embed Subtype.val _ (.identity _) a
  right s := by
    let t := fun y : {y // A.shape (r y) = s} => (⟨r y.val,y.property⟩ : {x // A.shape x = s})
    intro i j
    have a := ((A.right s).read t (.identity _)) i j
    exact ext.embed Subtype.val _ (.identity _) a

end Holant.Oracle.Chart.JointFrame
