import Holant.CartanMatrix
import Holant.SharedProjection

/-! Matching moves a commutator to the opposite position in reverse
order. Two distinct partners force exact commutation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

open Holant.Cartan

variable {f : Config B → ℂ} {i j k : I}

theorem moved {M N : Op (B i)} {W Z : Op (B j)} (h : i ≠ j)
    (hm : slot (one B i) M f = slot (one B j) W f)
    (hn : slot (one B i) N f = slot (one B j) Z f) :
    slot (one B i) (br M N) f = slot (one B j) (br Z W) f := by
  have hd : Disjoint ({i} : Finset I) {j} := by simpa using h
  rw [br,br,slot_scale,slot_scale,slot_sub,slot_sub,slot_mul,slot_mul,hn,hm,
    slot_commute _ _ f hd,slot_commute _ _ f hd,hm,hn,← slot_mul,← slot_mul]

theorem disjoint_moves [DecidableEq (B i)]
    (hf : (reduced f (one B i)).PosDef) {M N : Op (B i)} {W : Op (B j)} {Z : Op (B k)}
    (h : i ≠ j) (h' : i ≠ k) (hd : j ≠ k)
    (hm : slot (one B i) M f = slot (one B j) W f)
    (hn : slot (one B i) N f = slot (one B k) Z f) :
    br M N = 0 := by
  apply br_zero.mpr
  apply (slot_faithful _ _).mp hf
  dsimp only
  rw [slot_mul,slot_mul,hn,hm,slot_commute _ _ _ (by simpa using h'),
    slot_commute (one B i) _ _ (by simpa using h),hm,hn]
  exact slot_commute _ _ _ (by simpa using hd.symm) _ _

end Holant.Pauli.Change
