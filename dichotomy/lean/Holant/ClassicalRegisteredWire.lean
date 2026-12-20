import Holant.ResidueRegisteredUnion
import Holant.ClassicalRouteWire

/-! Reversing a physical wire transposes each adjacent matrix index. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional
open Matrix Channel Cook.Directed Physical
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y C D I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : Placement C D X} {Q : Placement C D Y} {e : X ≃ Y}

def packedTurn (e : X ≃ Y) : X × X ≃ Y × Y :=
  (Equiv.prodComm X X).trans (e.prodCongr e)

theorem outer_mirror (e : X ≃ Y) (M : Op X) :
    outer (mirror e M) = (outer M).submatrix (packedTurn e).symm (packedTurn e).symm := rfl

theorem mirror_outer (e : X ≃ Y) (M : Op X) (adj : Mᴴ = M) :
    outer (M.submatrix e.symm e.symm) = mirror (packedTurn e) (outer M) := by
  have starEntry (a b : X) : star (M a b) = M b a := congrFun (congrFun adj b) a
  ext ⟨a,b⟩ ⟨c,d⟩
  change M (e.symm a) (e.symm b) * star (M (e.symm c) (e.symm d)) =
    M (e.symm d) (e.symm c) * star (M (e.symm b) (e.symm a))
  rw [starEntry,starEntry,mul_comm]

theorem mirror_smul (e : X ≃ Y) (c : ℂ) (M : Op X) :
    mirror e (c • M) = c • mirror e M := rfl

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem packed_order (h : Placement.Order P.dual Q e) :
    Placement.Order (matrices P) (matrices Q) (packedTurn e) := by
  have a := dual_order h
  rw [double_dual] at a
  exact (Conditional.swap _ _).seq (h.parallel a)

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem repacked_order (h : Placement.Order P Q e) :
    Placement.Order (matrices P).dual (matrices Q) (packedTurn e) := by
  unfold matrices
  rw [Physical.dual_pair,double_dual]
  exact (Conditional.swap _ _).seq (h.parallel (dual_order h))

theorem allows_mirror (h : Placement.Order P.dual Q e) (M : Op X) :
    Q.Allows S (mirror e M) ↔ P.Allows S M := by
  constructor
  · intro g
    have a := dual_order h.inverse
    rw [double_dual] at a
    have back : P.Allows S (mirror e.symm (mirror e M)) := a.inverse.move (allows_dual g)
    rwa [mirror_back] at back
  exact fun g => h.inverse.move (allows_dual g)

theorem mirror_double_control [Fintype I] (e : X ≃ Y) (E : I → Op X)
    (M : I → Op ((X × X) × (X × X))) :
    Register.control (fun j => mirror e (E j))
        (fun j => mirror (packedTurn (packedTurn e)) (M j)) =
      mirror (e.prodCongr (packedTurn (packedTurn e))) (Register.control E M) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,mirror,
    Matrix.transpose_apply,Matrix.submatrix_apply]
  rfl

theorem doubleControl_turn [Fintype I] (h : Placement.Order P.dual Q e) (E : I → Op X)
    (M : I → Op ((X × X) × (X × X))) :
    (Q.pair (matrices (matrices Q))).Allows S
        (Register.control (fun j => mirror e (E j))
          (fun j => mirror (packedTurn (packedTurn e)) (M j))) ↔
      (P.pair (matrices (matrices P))).Allows S (Register.control E M) := by
  rw [mirror_double_control]
  apply allows_mirror
  rw [Physical.dual_pair]
  exact h.parallel (repacked_order (packed_order h))

end Holant.Pauli.Conditional
