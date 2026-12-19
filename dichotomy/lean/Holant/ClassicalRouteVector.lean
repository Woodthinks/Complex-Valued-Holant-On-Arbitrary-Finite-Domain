import Holant.ClassicalRouteMove

/-!
# Controlled vectorization

An evaluation wire and its dual turn a square gate into the outer
product of its vectorization. The control is retained throughout.
The resulting new register is therefore available on two copies of
the original placement.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
  {E : I → Op A}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X}

theorem outer_wire (T : Op X) :
    (T ⊗ₖ (1 : Op X)) * Triangle.wire X * (T ⊗ₖ (1 : Op X))ᴴ =
      vecMulVec (pack T) (star (pack T)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change _ = T a b * star (T c d)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Triangle.wire, Triangle.delta,Matrix.one_apply,apply_ite (starRingEnd ℂ)]

omit [DecidableEq X] [Fintype X] in
theorem independent (H : Physical S) (h : Code S P E)
    {T : Op X} (ht : Q.Allows S T) :
    (P.pair Q).Allows S (Register.control E (fun _ => T)) := by
  have he := (h.one H).pair ht
  refine Eq.mp (congrArg ((P.pair Q).Allows S) ?_) he
  rw [Display.diag_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Register.control, Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

omit [DecidableEq A] [DecidableEq X] [Fintype X] [Nonempty D] in
theorem control_adjoint (H : Physical S) (h : Sectors E) {T : I → Op X}
    (ht : (P.pair Q).Allows S (Register.control E T)) :
    (P.pair Q).Allows S (Register.control E (fun i => (T i)ᴴ)) := by
  have he := ht.adjoint H.adjoint
  simpa only [Register.control,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,h.adj]
    using he

theorem vectorize (H : Physical S) (h : Code S P E) {T : I → Op X}
    (ht : (P.pair Q).Allows S (Register.control E T)) :
    (P.pair (Q.pair Q.dual)).Allows S
      (Register.control E (fun i => vecMulVec (pack (T i)) (star (pack (T i))))) := by
  have g : Q.dual.Allows S 1 := Placement.allows_one H.identity H.ports
  have ha : (P.pair (Q.pair Q.dual)).Allows S
      (Register.control E (fun i => T i ⊗ₖ (1 : Op X))) := by
    rw [raised]
    exact (assoc P Q Q.dual).inverse.move (ht.pair g)
  have hw : (Q.pair Q.dual).Allows S (Triangle.wire X) := H.wire Q
  have he := (ha.mul (independent H h hw)).mul (control_adjoint H h.sectors ha)
  simp only [h.sectors.mul, outer_wire] at he
  exact he

variable {J : Type} [Fintype J] [DecidableEq I]

theorem keys (H : Physical S) (h : Code S P E) {T : I → Op X}
    (ht : (P.pair Q).Allows S (Register.control E T))
    (hr : Rigid (fun i => pack (T i))) {u : J → X × X → ℂ}
    (hu : Encodes (fun i => pack (T i)) u) :
    Fintype.card J ≤ Fintype.card X * Fintype.card X ∧
      Code S (Q.pair Q.dual) (fun j => line (u j)) ∧
      (P.pair (Q.pair Q.dual)).Allows S
        (Reader.controlled E (fun j => line (u j))
          (fun i j => if pack (T i) = u j then 1 else 0)) := by
  simpa only [Fintype.card_prod] using bounded H h hr hu (vectorize H h ht)

end Route

end Holant.Pauli

