import Holant.ClassicalRouteWidth
import Holant.ClassicalMirror

/-!
# Trace pairing of distinct pure transfers

The reverse route uses a transpose of the entire folded gate. For
a pure visit this is the inverse transfer, with the two supports
interchanged. Appending the same reversed route to two choices makes
the first a supported identity. Orthogonality for these longer paths
then becomes a trace equation invariant under a change of frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X K : Type} [Field K]

def backwards (A : MapOn X K) : MapOn X K :=
  Matrix.of fun x y => A (y.2,y.1) (x.2,x.1)

theorem backwards_conjugation (M N : Matrix X X K) :
    backwards (C M N) = C N M := Matrix.ext fun _ _ => mul_comm _ _

theorem backwards_fold (A : Map X X) :
    fold (backwards A) = (fold A)ᵀ.submatrix (Equiv.prodComm X X) (Equiv.prodComm X X) := rfl

theorem self_Y {P : Op X} (h : Pᴴ = P) : (Y P)ᴴ = Y P := by
  ext i j
  have e (a b : X) : star (P b a) = P a b :=
    congrFun (congrFun h a) b
  change star (P j.1 i.1 * P i.2 j.2) = P i.1 j.1 * P j.2 i.2
  rw [star_mul,e,e,mul_comm]

variable [Fintype X] [DecidableEq X]
  {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {U V : Placement α D X} {A B : Map X X}

omit [Fintype X] [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem Both.back (h : Both S U V A B) : Both S V U (backwards A) (backwards A) := by
  obtain ⟨T,I,_,_,_,_,P,E,F,hk,hg,i,j,rfl,rfl⟩ := h
  refine ⟨T,I,inferInstance,inferInstance,inferInstance,inferInstance,P,E,
    fun i => backwards (F i),hk,?_,i,i,rfl,rfl⟩
  have he := Placement.Allows.reverse hg
  rw [Physical.dual_pair,double_dual,Register.reverse_control] at he
  have ht := ((same P).parallel (swap U.dual V)).move he
  rw [control_move] at ht
  exact ht

variable {P Q M N L : Op X} {p : Prop}

theorem Both.trace_orth (H : Physical S) (h : Both S U V A B)
    (hp : Pᴴ = P) (a : Pure P Q M N) (e : A = C M N)
    (b : Step P Q L B p) (ne : A ≠ B) :
    trace (B * backwards A) = 0 := by
  have g := Both.append H h h.back
  have hu : A * backwards A = Y P := by rw [e,backwards_conjugation,C_mul_C,a.right]
  have hv : backwards A * A = Y Q := by rw [e,backwards_conjugation,C_mul_C,a.left]
  rw [hu] at g
  have n : Y P ≠ B * backwards A := by
    intro hz
    have ha : Y P * A = A := by rw [e,Y,C_mul_C,a.onP,a.onP']
    exact ne (by rw [← ha,hz,Matrix.mul_assoc,hv,last_anchor b])
  have v : Step Q P N (backwards A) True := by
    refine ⟨b.finish,b.start,fun _ => ⟨M,⟨a.left,a.right,a.onQ,a.onP⟩,?_⟩,
      fun h => (h trivial).elim⟩
    rw [e,backwards_conjugation]
  have f : Step P P P (Y P) True := by
    have hs := b.start.square
    exact ⟨b.start,b.start,fun _ => ⟨P,⟨hs,hs,hs,hs⟩,rfl⟩,fun h => (h trivial).elim⟩
  have t := b.comp v
  have ht := Both.inner H g (normalized_step f) (normalized_step t)
    (map_live f) (map_live t) n
  rwa [self_Y hp,t.anchor] at ht

end Route

end Holant.Pauli

