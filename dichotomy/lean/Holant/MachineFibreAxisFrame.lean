import Holant.MachineFibreOrientedTrace
import Holant.MachineRouteSlotRetype

/-! A wire carries one pair of rectangular matrices for both endpoints.
Its sign controls only the transpose. Local readings recover this pair
after numbering the outside alphabet and the row letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical

structure AxisFrame (D A K : Type) where
  U : Matrix (D × D) (A × A) K
  V : Matrix (A × A) (D × D) K

namespace AxisFrame
variable {D I Y X A K : Type} [Fintype D] [Fintype I] [Fintype Y]
  [Fintype X] [Fintype A] [Field K]
  (w : AxisFrame D A K)

def directed (side : Bool) : AxisFrame D A K :=
  if side then ⟨w.Vᵀ,w.Uᵀ⟩ else w

def Matches (num : X ≃ D × D) (f : Y ≃ A) {P : Matrix X X K} (s : SlotLift P Y) : Prop :=
  s.U = w.U.submatrix num (f.prodCongr f) ∧ s.V = w.V.submatrix (f.prodCongr f) num

omit [Fintype A] in
theorem read_directed {P : Matrix X X K} {Q : Matrix (D × D) (D × D) K}
    (s : SlotLift P Y) (a : SlotLift Q I) (num : X ≃ D × D) (g : I ≃ A) (f : Y ≃ I)
    (side : Bool)
    (localU : w.U.submatrix id (g.prodCongr g) = a.U)
    (localV : w.V.submatrix (g.prodCongr g) id = a.V)
    (hu : s.U = (((a.oriented side).retype f).reindex num).U)
    (hv : s.V = (((a.oriented side).retype f).reindex num).V) :
    (w.directed side).Matches num (f.trans g) s := by
  unfold Matches
  rw [hu,hv]
  cases side
  · change (a.U.submatrix id (f.prodCongr f)).submatrix num id = _ ∧
      (a.V.submatrix (f.prodCongr f) id).submatrix id num = _
    rw [← localU,← localV]
    exact ⟨rfl,rfl⟩
  · change (a.Vᵀ.submatrix id (f.prodCongr f)).submatrix num id = _ ∧
      (a.Uᵀ.submatrix (f.prodCongr f) id).submatrix id num = _
    rw [← localU,← localV]
    exact ⟨rfl,rfl⟩

theorem read_law {P : Matrix X X K} {Q : Matrix (D × D) (D × D) K}
    (s : SlotLift P Y) (a : SlotLift Q I) (num : X ≃ D × D) (f : Y ≃ I) (side : Bool)
    (law : a.TraceLaw)
    (hu : s.U = (((a.oriented side).retype f).reindex num).U)
    (hv : s.V = (((a.oriented side).retype f).reindex num).V) :
    (s.reindex num.symm).TraceLaw := by
  apply ((law.oriented side).retype f).of_matrices
  · change s.U.submatrix num.symm id = _
    rw [hu]
    ext i j
    exact congrArg (fun r => ((a.oriented side).retype f).U r j) (num.apply_symm_apply i)
  · change s.V.submatrix id num.symm = _
    rw [hv]
    ext i j
    exact congrArg (fun r => ((a.oriented side).retype f).V i r) (num.apply_symm_apply j)

theorem matrices {P : Matrix X X K} {s : SlotLift P Y} {num : X ≃ D × D} {f : Y ≃ A}
    (h : w.Matches num f s) :
    let s' := (s.reindex num.symm).retype f.symm
    s'.U = w.U ∧ s'.V = w.V := by
  let e := f.prodCongr f
  constructor
  · change (s.U.submatrix num.symm id).submatrix id e.symm = w.U
    rw [h.1]
    ext i j
    exact congrArg₂ w.U (num.apply_symm_apply i) (e.apply_symm_apply j)
  · change (s.V.submatrix id num.symm).submatrix e.symm id = w.V
    rw [h.2]
    ext i j
    exact congrArg₂ w.V (e.apply_symm_apply i) (num.apply_symm_apply j)

end AxisFrame
end Holant.Oracle.Transfer
