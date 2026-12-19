import Holant.ChannelFlagPairValue

/-!
# Transport of a factored tensor and its algebraic dual
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

open Rigid

namespace Form

variable (A : Form K X)

def raw (rev : Bool) (x : A.Key) :=
  (if rev then A.d else A.f) x.1 *
    ∏ r, ((if rev then A.N else A.M) r).val (x.2.2 r) (x.2.1 r)

def value (rev : Bool) (g : Frames K X) (x : A.Key) :=
  if rev then A.dual g x else A.primal g x

def kernel (rev : Bool) (g : Frames K X) (x y : A.Key) :=
  (∏ i, (face rev (A.onReg g i)).val (x.1 i) (y.1 i)) *
    ∏ r, (face rev (A.onSrc g r)).inv (y.2.1 r) (x.2.1 r) *
      (face rev (A.onDst g r)).val (x.2.2 r) (y.2.2 r)

theorem expand (rev : Bool) (g : Frames K X) (x : A.Key) :
    A.value rev g x = ∑ y, A.kernel rev g x y * A.raw rev y := by
  let u := if rev then A.d else A.f
  let W := if rev then A.N else A.M
  let q := fun i => face rev (A.onReg g i)
  let p := fun r => face rev (A.onSrc g r)
  let s := fun r => face rev (A.onDst g r)
  have e : A.value rev g x = forward q u x.1 *
      ∏ r, (framed (p r) (s r) (W r)).val (x.2.2 r) (x.2.1 r) := by
    cases rev
    · rfl
    · change opposite _ _ _ * _ = _
      rw [opposite_value]
      rfl
  rw [e,pairs_value,Fintype.sum_prod_type]
  change (∑ y, (∏ i, (q i).val (x.1 i) (y i)) * u y) * _ = _
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  exact mul_mul_mul_comm _ _ _ _


end Form


end Link
end Holant.Channel.Filtration