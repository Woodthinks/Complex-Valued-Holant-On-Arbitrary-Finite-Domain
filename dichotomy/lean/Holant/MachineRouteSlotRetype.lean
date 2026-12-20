import Holant.MachineRouteJointSlotVisits

/-! Reindex only the native slot alphabet while preserving the
physical matrix projector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer
open scoped Classical

variable {X A B K : Type} [Fintype X] [Fintype A] [Fintype B] [Field K]
  {P : Matrix X X K} (s : SlotLift P B) (e : A ≃ B)

def retype : SlotLift P A where
  U := s.U.submatrix id (e.prodCongr e)
  V := s.V.submatrix (e.prodCongr e) id
  project := by
    change s.U.submatrix (Equiv.refl X) (e.prodCongr e) *
      s.V.submatrix (e.prodCongr e) (Equiv.refl X) = P
    rw [Matrix.submatrix_mul_equiv,s.project]
    rfl
  inverse := by
    change s.V.submatrix (e.prodCongr e) (Equiv.refl X) *
      s.U.submatrix (Equiv.refl X) (e.prodCongr e) = 1
    rw [Matrix.submatrix_mul_equiv,s.inverse,Matrix.submatrix_one_equiv]

/-- Retyping the two native alphabets transports both coefficient
matrices and preserves the physical bridge. -/
theorem retype_bridge {Y Z : Type} [Fintype Y] [Fintype Z]
    {Q : Matrix X X K} (t : SlotLift Q Y) (f : Z ≃ Y)
    (M : Matrix B Y K) (N : Matrix Y B K) :
    (s.retype e).bridge (t.retype f) (M.submatrix e f) (N.submatrix f e) =
      s.bridge t M N := by
  let ee := e.prodCongr e
  let ff := f.prodCongr f
  have middle : between (M.submatrix e f) (N.submatrix f e) =
      (between M N).submatrix ee ff := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  change (s.U.submatrix id ee) * between (M.submatrix e f) (N.submatrix f e) *
      (t.V.submatrix ff id) = _
  rw [middle,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

theorem retype_refl : s.retype (Equiv.refl B) = s := by
  have e : ((Equiv.refl B).prodCongr (Equiv.refl B) : B × B → B × B) = id := by
    funext ⟨a,b⟩
    rfl
  cases s
  simp only [retype,e,Matrix.submatrix_id_id]

theorem retype_bridge_right {Y Z : Type} [Fintype Y] [Fintype Z]
    {Q : Matrix X X K} (t : SlotLift Q Y) (f : Z ≃ Y)
    (M : Matrix B Y K) (N : Matrix Y B K) :
    s.bridge (t.retype f) (M.submatrix id f) (N.submatrix f id) = s.bridge t M N := by
  have result := s.retype_bridge (Equiv.refl B) t f M N
  rw [s.retype_refl] at result
  exact result

theorem retype_bridge_left {Y Z : Type} [Fintype Y] [Fintype Z]
    {Q : Matrix X X K} (t : SlotLift Q Y) (f : Z ≃ Y)
    (M : Matrix Y B K) (N : Matrix B Y K) :
    (t.retype f).bridge s (M.submatrix f id) (N.submatrix id f) = t.bridge s M N := by
  have result := t.retype_bridge f s (Equiv.refl B) M N
  rw [s.retype_refl] at result
  exact result

end Holant.Oracle.Transfer.SlotLift
