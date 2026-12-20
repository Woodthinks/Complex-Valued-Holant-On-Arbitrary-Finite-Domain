import Holant.MachineRouteBridgeGauge
import Holant.MachineRouteSlotRetype
import Holant.MachineRouteSpinSupport

/-! Transport of a selected pure column between the finite numbering used
by the reader and the actual letters of the measured fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 110000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {K L X Y A B S T : Type} [Field K] [Field L]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype S] [Fintype T]
  {P Q : Matrix X X K} {R U : Matrix Y Y L}

def Numbered (φ : K →+* L) (idx : X ≃ Y) (s : SlotLift P A) (u : SlotLift R S) (a : S ≃ A) : Prop :=
  s.U.map φ = u.U.submatrix idx (a.symm.prodCongr a.symm) ∧
    s.V.map φ = u.V.submatrix (a.symm.prodCongr a.symm) idx

variable {φ : K →+* L} {idx : X ≃ Y}
  {s : SlotLift P A} {t : SlotLift Q B} {u : SlotLift R S} {v : SlotLift U T}
  {a : S ≃ A} {b : T ≃ B}

theorem Numbered.retype (h : Numbered φ idx s u a) (e : B ≃ A) :
    Numbered φ idx (s.retype e) u (a.trans e.symm) := by
  constructor
  · exact congrArg (fun M => M.submatrix id (e.prodCongr e)) h.1
  · exact congrArg (fun M => M.submatrix (e.prodCongr e) id) h.2

theorem Numbered.bridge (h : Numbered φ idx s u a) (g : Numbered φ idx t v b)
    (M : Matrix A B K) (N : Matrix B A K) :
    (s.bridge t M N).map φ =
      (u.bridge v ((M.map φ).submatrix a b) ((N.map φ).submatrix b a)).submatrix idx idx := by
  have mid : between (M.map φ) (N.map φ) =
      (between ((M.map φ).submatrix a b) ((N.map φ).submatrix b a)).submatrix
        (a.symm.prodCongr a.symm) (b.symm.prodCongr b.symm) := by
    ext ⟨i,j⟩ ⟨x,y⟩
    simp [between]
  rw [map_slot_bridge,h.1,g.2,mid,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

theorem Numbered.transfer (h : Numbered φ idx s u a) (g : Numbered φ idx t v b)
    (M : Matrix A B K) (N : Matrix B A K) :
    ((C (s.bridge t M N) (t.bridge s N M)).submatrix
      (idx.symm.prodCongr idx.symm) (idx.symm.prodCongr idx.symm)).map φ =
    C (u.bridge v ((M.map φ).submatrix a b) ((N.map φ).submatrix b a))
      (v.bridge u ((N.map φ).submatrix b a) ((M.map φ).submatrix a b)) := by
  change ((C (s.bridge t M N) (t.bridge s N M)).map φ).submatrix
    (idx.symm.prodCongr idx.symm) (idx.symm.prodCongr idx.symm) = _
  rw [conjugation_map,h.bridge g M N,g.bridge h N M]
  ext ⟨i,j⟩ ⟨x,y⟩
  simp [C,conjugation]

end Holant.Oracle.Transfer.SlotLift
