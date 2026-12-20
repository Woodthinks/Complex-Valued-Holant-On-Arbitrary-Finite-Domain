import Holant.MachineTerminalJointRouteSlot
import Holant.MachineTerminalJointRoutes

/-! Read the searched joint frame with a dynamic selected sector and a
fixed finite shape. The same frame constructs the route slot lift. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Oracle.Book Oracle.Transfer Matrix
open scoped Classical

variable {D I X Y : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q) (r : Y → X) (j : Y → Fin b)
  (live : ∀ y,P (r y) (j y) ≠ 0) (s : Shape I d)
  (shape : ∀ y,(A.books (j y)).shape ⟨r y,live y⟩ = s)

def selectedFrameU (y : Y) : Matrix D (ShapeWord s) (K (r y)) :=
  ((A.books (j y)).U ⟨r y,live y⟩).submatrix id (Equiv.cast (congrArg ShapeWord (shape y).symm))

def selectedFrameV (y : Y) : Matrix (ShapeWord s) D (K (r y)) :=
  ((A.books (j y)).V ⟨r y,live y⟩).submatrix (Equiv.cast (congrArg ShapeWord (shape y).symm)) id

omit [Nonempty D] in
theorem selectedFrame_fit (y : Y) :
    Fits (P (r y) (j y)) (Q (r y) (j y)) (shapeSlot s)
      (selectedFrameU A r j live s shape y) (selectedFrameV A r j live s shape y) := by
  have h := (A.books (j y)).fit ⟨r y,live y⟩
  cases shape y
  simpa [selectedFrameU,selectedFrameV] using h

omit [Nonempty D] in
theorem selectedFrame_read (hr : Computes code (fun y => enc (r y))) (hj : Tests code j) :
    MatRead code (e.pull r) (selectedFrameU A r j live s shape) ∧
      MatRead code (e.pull r) (selectedFrameV A r j live s shape) := by
  constructor
  · intro a z
    apply hj.casesOn
    intro sector
    let state (y : {y // j y = sector}) : (A.books sector).At s :=
      ⟨⟨r y.val,by simpa [y.property] using live y.val⟩,
        by obtain ⟨y,rfl⟩ := y; exact shape y⟩
    have read := ((A.books sector).left s a z).read state (hr.read Subtype.val (.identity _))
    apply read.cong
    rintro ⟨y,rfl⟩
    rfl
  · intro z a
    apply hj.casesOn
    intro sector
    let state (y : {y // j y = sector}) : (A.books sector).At s :=
      ⟨⟨r y.val,by simpa [y.property] using live y.val⟩,
        by obtain ⟨y,rfl⟩ := y; exact shape y⟩
    have read := ((A.books sector).right s z a).read state (hr.read Subtype.val (.identity _))
    apply read.cong
    rintro ⟨y,rfl⟩
    rfl

def selectedRouteSlot (i : I) (positive : 0 < (s i).val)
    (unit : ∀ y,(Fintype.card (Rest (ShapeLetter s) i) : K (r y)) ≠ 0)
    (y : Y) : SlotLift (Q (r y) (j y) i) (ShapeLetter s i) :=
  (selectedFrame_fit A r j live s shape y).routeShapeSlot i positive (unit y)

omit [Nonempty D] in
theorem selectedRouteSlot_read (hr : Computes code (fun y => enc (r y))) (hj : Tests code j)
    (ops : (e.pull r).RingOps false (fun _ => True) code)
    (i : I) (positive : 0 < (s i).val)
    (unit : ∀ y,(Fintype.card (Rest (ShapeLetter s) i) : K (r y)) ≠ 0) :
    MatRead code (e.pull r) (fun y => (selectedRouteSlot A r j live s shape i positive unit y).U) ∧
      MatRead code (e.pull r) (fun y => (selectedRouteSlot A r j live s shape i positive unit y).V) := by
  obtain ⟨u,v⟩ := selectedFrame_read A r j live s shape hr hj
  exact Fits.routeShapeSlot_read (selectedFrame_fit A r j live s shape) ops u v i positive unit

end Holant.Oracle.Chart.JointFrame.Aligned
