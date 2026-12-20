import Holant.MachineRouteSlotRetype
import Holant.ClassicalRouteGaugeBridge
import Holant.ClassicalRouteSpinComparison
import Holant.MachineRoutePairProjectiveReindex
import Holant.ClassicalRouteSlotRescale

/-! Changing the two letter bases, renumbering the outer indices and
applying the two physical frames commutes with forming the bridge. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A B Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P Q : Matrix X X K}
  (s : SlotLift P A) (t : SlotLift Q B) (e : Y ≃ X) (a : Z ≃ A) (b : Z ≃ B)
  (g h : Coordinates X K)

def numberedSlot : SlotLift ((g.reindex e).U * P.submatrix e e * (g.reindex e).V) Z :=
  Along.SlotCoordinates.reframe ((s.retype a).reindex e) (g.reindex e)

omit [DecidableEq X] [DecidableEq Y] in
theorem bridge_numbered (M : Matrix A B K) (N : Matrix B A K) :
    (s.reindex e).bridge (t.reindex e) M N = (s.bridge t M N).submatrix e e := by
  change s.U.submatrix e (Equiv.refl _) * (between M N).submatrix (Equiv.refl _) (Equiv.refl _) *
      t.V.submatrix (Equiv.refl _) e = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

theorem bridge_coordinates (M : Matrix A B K) (N : Matrix B A K) :
    (s.numberedSlot e a g).bridge (t.numberedSlot e b h) (M.submatrix a b) (N.submatrix b a) =
      (g.reindex e).U * (s.bridge t M N).submatrix e e * (h.reindex e).V := by
  have eq := (s.retype a).bridge_numbered (t.retype b) e (M.submatrix a b) (N.submatrix b a)
  rw [s.retype_bridge a t b] at eq
  rw [← eq]
  simp only [numberedSlot,Along.SlotCoordinates.reframe,bridge,Matrix.mul_assoc]

def placedSlot (F F' : Matrix A A K) (left : F' * F = 1) (right : F * F' = 1) :=
  (s.numberedSlot e a g).gauge (F.submatrix a a) (F'.submatrix a a)
    (projective_inverse_reindex a F' F left right).1 (projective_inverse_reindex a F' F left right).2

theorem bridge_pair_coordinates
    (F F' : Matrix A A K) (G G' : Matrix B B K)
    (fl : F' * F = 1) (fr : F * F' = 1) (gl : G' * G = 1) (gr : G * G' = 1)
    (M : Matrix A B K) (N : Matrix B A K)
    (base : N * M = 1) (R R' : Matrix Z Z K) (c : K) (hc : c ≠ 0)
    (pair : R = c • (F.submatrix a a * M.submatrix a b * G'.submatrix b b))
    (unit : R * R' = 1) :
    let s' := s.placedSlot e a g F F' fl fr
    let t' := t.placedSlot e b h G G' gl gr
    (g.reindex e).U * (s.bridge t M N).submatrix e e * (h.reindex e).V = s'.bridge t' R R' ∧
      (h.reindex e).U * (t.bridge s N M).submatrix e e * (g.reindex e).V = t'.bridge s' R' R := by
  have left := projective_inverse_reindex a F' F fl fr
  have right := projective_inverse_reindex b G' G gl gr
  have inv : N.submatrix b a * M.submatrix a b = 1 := by
    rw [Matrix.submatrix_mul_equiv,base,Matrix.submatrix_one_equiv]
  obtain ⟨f,r⟩ := (s.numberedSlot e a g).projective_gauge_bridge_pair_explicit
    (t.numberedSlot e b h) _ _ _ _ left.1 left.2 right.1 right.2 _ _ _ _ _ hc inv pair unit
  rw [s.bridge_coordinates t e a b g h] at f
  rw [t.bridge_coordinates s e b a h g] at r
  exact ⟨f.symm,r.symm⟩

end Holant.Oracle.Transfer.SlotLift
