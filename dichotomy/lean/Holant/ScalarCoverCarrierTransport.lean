import Holant.MachineTerminalJointWordRead

/-! Passing from a live joint word to the carrier used by the sector
frame. The ordinal may be presented as a local label or as the label
of the incident wire. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x,Field (J x)] {e : Index J}
  {P : ∀ x,Fin b → Matrix D D (J x)} {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (J x)}
  (A : Aligned d enc e P Q) (x : X) {j t : {j : Fin b // P x j ≠ 0}} (same : j = t)

omit [Fintype I] [DecidableEq I] in
theorem cast_shape_digit {u v : Shape I d} (h : u = v) (z : ShapeWord u) (i : I) :
    ((Equiv.cast (congrArg ShapeWord h) z) i).val = (z i).val := by
  subst v
  rfl

namespace Aligned

def carry : ShapeWord (A.selectedShape x j.val j.property) ≃ SectorCarrier (A.sectors.size x t.val) :=
  (Equiv.cast (congrArg (fun u : {j : Fin b // P x j ≠ 0} =>
    ShapeWord (A.selectedShape x u.val u.property)) same)).trans
    ((A.books t.val).letters ⟨x,t.property⟩).symm

theorem carry_digit (z : ShapeWord (A.selectedShape x j.val j.property)) (i : I) :
    ((A.books t.val).letters ⟨x,t.property⟩ (A.carry x same z) i).val = (z i).val := by
  subst t
  exact congrArg (fun w : ShapeWord (A.selectedShape x j.val j.property) => (w i).val)
    (((A.books j.val).letters ⟨x,j.property⟩).apply_symm_apply z)

theorem carry_left (z : ShapeWord (A.selectedShape x j.val j.property)) (a : D) :
    A.sectors.U x t.val a (A.carry x same z) = (A.books j.val).U ⟨x,j.property⟩ a z := by
  subst t
  exact congrArg ((A.books j.val).U ⟨x,j.property⟩ a)
    (((A.books j.val).letters ⟨x,j.property⟩).apply_symm_apply z)

theorem carry_right (z : ShapeWord (A.selectedShape x j.val j.property)) (a : D) :
    A.sectors.V x t.val (A.carry x same z) a = (A.books j.val).V ⟨x,j.property⟩ z a := by
  subst t
  exact congrArg (fun w => (A.books j.val).V ⟨x,j.property⟩ w a)
    (((A.books j.val).letters ⟨x,j.property⟩).apply_symm_apply z)

end Aligned
end Holant.Oracle.Chart.JointFrame
