import Holant.ClassicalRouteGate

/-!
# Prefix transition relations

The gate for an extended prefix acts first on the old histories
and the new visit. Grouping the latter with the output key and
descending the histories to their keys gives the ternary transition
relation. The new visit can subsequently be read on any tuple of
physical coordinates, with repetitions allowed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A B X Y I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] [DecidableEq Y]
  {E : I → Op A} {F : J → Op B} {T : K → Op X} {V : L → Op Y}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {R : Placement C D X} {U : Placement C D Y}

omit [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] [DecidableEq Y]
    [DecidableEq D] [Nonempty D] in
theorem curry {w : I × K → L → ℂ}
    (g : ((P.pair R).pair U).Allows S (Reader.controlled (prod E T) V w)) :
    (P.pair (R.pair U)).Allows S (Register.control E
      (fun i => Display.diag (prod T V) (fun z => w (i,z.1) z.2))) := by
  have h := (assoc P R U).inverse.move g
  refine Eq.mp (congrArg ((P.pair (R.pair U)).Allows S) ?_) h
  ext ⟨a,x,y⟩ ⟨b,z,t⟩
  change Reader.controlled (prod E T) V w ((a,x),y) ((b,z),t) = _
  simp only [Reader.controlled,Register.control,Display.diag,prod,Fintype.sum_prod_type,
    Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq A] in
theorem transition (H : Physical S) (h : Code S P E) (k : Code S Q F)
    {r : I → J → Prop} {w : I × K → L → ℂ} {z : J → K → L → ℂ}
    (he : ∀ j, ∃ i, r i j)
    (hg : (P.pair Q).Allows S
      (Reader.controlled E F (fun i j => if r i j then 1 else 0)))
    (g : ((P.pair R).pair U).Allows S (Reader.controlled (prod E T) V w))
    (ht : ∀ i j, r i j → ∀ k l, w (i,k) l = z j k l) :
    (Q.pair (R.pair U)).Allows S
      (Reader.controlled F (prod T V) (fun j p => z j p.1 p.2)) := by
  rw [as_control]
  refine transfer H h k he hg (curry g) ?_
  intro i j hij
  exact congrArg (Display.diag (prod T V)) (funext fun p => ht i j hij p.1 p.2)


end Route

end Holant.Pauli

