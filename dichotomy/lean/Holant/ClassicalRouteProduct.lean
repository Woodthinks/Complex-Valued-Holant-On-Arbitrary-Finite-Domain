import Holant.ClassicalRouteVector
import Holant.ClassicalBranches

/-!
# Products of controlled matrix-space maps

A matrix-space map with input X and output Y is realized by an
ordinary operator on X × Y. An evaluation wire contracts the two
middle indices of consecutive maps. The physical registers of the
two visits are independent, even at a repeated vertex.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A B X Y Z I J : Type} [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq A]
  [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {E : I → Op A} {F : J → Op B}

abbrev Map (X Y : Type) := Matrix (Y × Y) (X × X) ℂ

def fold (M : Map X Y) : Op (X × Y) :=
  Matrix.of fun x y => M (x.2,y.2) (x.1,y.1)

def joined (M : Map X Y) (N : Map Y Z) : Op ((X × Z) × Y × Y) :=
  Matrix.of fun x y => fold M (x.1.1,x.2.1) (y.1.1,y.2.1) *
    fold N (x.2.2,x.1.2) (y.2.2,y.1.2)

theorem contract (M : Map X Y) (N : Map Y Z) :
    Channel.left (joined M N * ((1 : Op (X × Z)) ⊗ₖ Triangle.wire Y)) =
      fold (N * M) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Channel.left,Matrix.mul_apply,Fintype.sum_prod_type,Triangle.wire,Triangle.delta,
    Matrix.one_apply,joined,fold,mul_comm]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B}
  {R : Placement C D X} {T : Placement C D Y} {U : Placement C D Z}
  {M : I → Map X Y} {N : J → Map Y Z}

def Available (S : Set (Gate G D)) (P : Placement C D A) (E : I → Op A)
    (R : Placement C D X) (T : Placement C D Y) (M : I → Map X Y) : Prop :=
  (P.pair (R.pair T)).Allows S (Register.control E fun i => fold (M i))

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq A]
    [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq D]
    [Nonempty D] in
theorem joined_control (h : Available S P E R T M) (k : Available S Q F T.dual U N) :
    ((P.pair Q).pair ((R.pair U).pair (T.pair T.dual))).Allows S
      (Register.control (prod E F) (fun ij => joined (M ij.1) (N ij.2))) := by
  have lo := (interleave R U T T.dual).seq ((same _).parallel (swap U T.dual))
  have order := ((same (P.pair Q)).parallel lo).seq
    (interleave P Q (R.pair T) (T.dual.pair U))
  have he := order.move (Placement.Allows.pair h k)
  refine Eq.mp (congrArg (((P.pair Q).pair ((R.pair U).pair (T.pair T.dual))).Allows S) ?_) he
  ext ⟨⟨a,b⟩,⟨x,z⟩,y,t⟩ ⟨⟨c,d⟩,⟨v,w⟩,r,s⟩
  change Register.control E (fun i => fold (M i)) (a,x,y) (c,v,r) *
    Register.control F (fun j => fold (N j)) (b,t,z) (d,s,w) = _
  simp only [Register.control,prod,joined,Matrix.of_apply,Matrix.sum_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem compose (H : Physical S) (f : Code S P E) (g : Code S Q F)
    (h : Available S P E R T M) (k : Available S Q F T.dual U N) :
    Available S (P.pair Q) (prod E F) R U (fun ij => N ij.2 * M ij.1) := by
  have hr : (R.pair U).Allows S 1 := Placement.allows_one H.identity H.ports
  have ht : (T.pair T.dual).Allows S (Triangle.wire Y) := H.wire T
  have he := (joined_control h k).mul (independent H (f.pair g) (hr.pair ht))
  rw [(f.pair g).sectors.mul] at he
  have ha := ((assoc (P.pair Q) (R.pair U) (T.pair T.dual)).move he).left
  rw [control_left] at ha
  simp only [contract] at ha
  exact ha

end Route

end Holant.Pauli

