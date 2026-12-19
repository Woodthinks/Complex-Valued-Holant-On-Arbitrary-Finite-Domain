import Holant.ClassicalRouteRigid

/-!
# Physical realization of all positive trace moments

For a closed route the evaluation wire on the endpoint pair
followed by one partial trace is precisely the partial trace of
the matrix-space map. Powers preserve the controlling label,
so one further partial trace realizes each positive moment.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
  {E : I → Op A} {M : I → Map X X}
  {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D A} {V : Placement α D X}

theorem close_wire (T : Map X X) :
    Channel.left (Triangle.wire X * fold T) = partialTrace T := by
  ext x y
  simp [Channel.left,Triangle.wire,Triangle.delta,fold,Matrix.mul_apply,Fintype.sum_prod_type,
    partialTrace]

theorem partial_realized (H : Physical S) (h : Code S U E)
    (hg : Available S U E V.dual V M) :
    (U.pair V.dual).Allows S (Register.control E (fun i => partialTrace (M i))) := by
  have hw : (V.dual.pair V).Allows S (Triangle.wire X) :=
    Triangle.wire_reverse (H.wire V)
  have ha := (independent H h hw).mul hg
  rw [h.sectors.mul] at ha
  have he := ((assoc U V.dual V).move ha).left
  rw [control_left] at he
  simpa only [close_wire] using he

omit [DecidableEq A] [DecidableEq D] [Nonempty D] in
theorem control_power (h : Sectors E) {W : I → Op X}
    (hg : (U.pair V).Allows S (Register.control E W)) {m : ℕ} (hm : 0 < m) :
    (U.pair V).Allows S (Register.control E (fun i => W i ^ m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hg
    | succ k =>
      have he := (ih (Nat.succ_pos k)).mul hg
      rw [h.mul] at he
      simpa only [pow_succ] using he

theorem gate_realized (H : Physical S) (h : Code S U E)
    (hg : Available S U E V.dual V M) {m : ℕ} (hm : 0 < m) :
    U.Allows S (Display.diag E (fun i => gate m (M i))) := by
  have ht := (control_power h.sectors (partial_realized H h hg) hm).left
  rw [Register.control,left_sum] at ht
  simpa only [Display.diag,left_tensor,gate] using ht

end Route

end Holant.Pauli

