import Holant.MachineFibreSlotBaseChange
import Holant.ResidueTerminalSelectedRouteEnd

/-! The two orderings of the same oriented slot differ by the outside
matrix numbering and the transport of the shape letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Transfer
open scoped Classical

variable {D I K L : Type} [Fintype D] [Fintype I] [DecidableEq I] [Field K] [Field L]
    {d : ℕ} {s t : Shape I d} {i j : I}

def letterTransport (hs : s = t) (hi : i = j) :
    ShapeLetter s i ≃ ShapeLetter t j :=
  Equiv.cast (by rw [hs,hi])

theorem Fits.routeShapeSlot_numbering
    {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
    {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}
    (h : Fits P Q (shapeSlot s) U V)
    (hs : s = t) (hi : i = j)
    (g : Fits P Q (shapeSlot t)
      (U.submatrix id (Equiv.cast (congrArg ShapeWord hs.symm)))
      (V.submatrix (Equiv.cast (congrArg ShapeWord hs.symm)) id))
    (a : 0 < (s i).val) (b : 0 < (t j).val)
    (c : (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0)
    (e : (Fintype.card (Rest (ShapeLetter t) j) : K) ≠ 0)
    (φ : K →+* L) (side : Bool) {R : Type} [Fintype R] (num : R ≃ D × D) :
    let S := (((h.routeShapeSlot i a c).oriented side).mapField φ)
    let T := (((g.routeShapeSlot j b e).oriented side).reindex num)
    let u := letterTransport hs hi
    let f := u.prodCongr u
    T.U.map φ = S.U.submatrix num f.symm ∧
      T.V.map φ = S.V.submatrix f.symm num := by
  subst t
  subst j
  exact ⟨rfl,rfl⟩

end Holant.Oracle.Chart.JointFrame
