import Holant.ClassicalLiftCheck
import Holant.ClassicalRouteProduct
import Holant.ClassicalProduct

/-!
# Physical implementation of the two-copy test
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Mixing Conditional Display Physical

variable {C D X Y A J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {B : Cook.Directed.Bundle C} {S : Set (Gate B D)}
  [Fintype J] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {P : Placement C D A} {Q : Placement C D X} {R : Placement C D Y} {E : J → Op A}

omit [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [DecidableEq D] [Nonempty D] in
theorem rear {L : J → Op (X × Y)} (hl : (P.pair (Q.pair R)).Allows S (Register.control E L)) :
    (P.pair (Q.pair R.dual)).Allows S (Register.control E (fun i => Register.reverseLast (L i))) := by
  have hv := (assoc P Q R.dual).inverse.move (((assoc P Q R).move hl).reverse)
  have he : Register.control E (fun i => Register.reverseLast (L i)) =
      (Register.reverseLast ((Register.control E L).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext ⟨a,x,y⟩ ⟨b,u,v⟩
    simp only [Register.control,Register.reverseLast,Matrix.submatrix_apply,
      Matrix.sum_apply,Matrix.kronecker_apply,Matrix.of_apply,
      Equiv.prodAssoc_symm_apply,Equiv.prodAssoc_apply]
  rw [he]
  exact hv

theorem turn_gate (H : Physical S) (h : Code S P E) {L : J → Op (X × X)}
    (hl : (P.pair (Q.pair Q)).Allows S (Register.control E L)) :
    (P.pair (matrices Q)).Allows S (Register.control E (fun i => turn (L i))) := by
  have he := hl.mul (Route.independent H h (Grid.flip_physical H Q))
  rw [h.sectors.mul] at he
  simp only [turn_eq]
  exact rear he

theorem test_gate (H : Physical S) (h : Code S P E) {T : J → Op (X × Y)}
    {F : Op (X × X)} {G : Op (Y × Y)}
    (ht : (P.pair (Q.pair R)).Allows S (Register.control E T))
    (hf : (Q.pair Q).Allows S F) (hg : (R.pair R).Allows S G) :
    (P.pair ((matrices Q).pair (matrices R))).Allows S
      (Register.control E (fun j => test (T j) F G)) := by
  have he : ((Q.pair R).pair (Q.pair R)).Allows S (across F G) :=
    (Conditional.interleave Q R Q R).move (hf.pair hg)
  have hd := (fiber H h.sectors ht ht).mul (Route.independent H h he)
  rw [h.sectors.mul] at hd
  exact Spread.repack (Physical.interleave Q R).inverse (turn_gate H h hd)

end Slot.Hilbert

end Holant.Pauli

