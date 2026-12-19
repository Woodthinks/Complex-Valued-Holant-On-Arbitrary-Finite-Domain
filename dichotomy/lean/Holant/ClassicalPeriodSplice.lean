import Holant.ClassicalPeriodRows
import Holant.ClassicalPeriodAction

/-!
# Product histories at a cut

Independent displays compose using the wire contraction. Mismatched
intermediate blocks are annihilated by matrix multiplication. No
separate restriction gadget is needed to join the histories.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {r s : J → J → Map X X → Prop}

def splice (r s : J → J → Map X X → Prop) (x z : J) (A : Map X X) : Prop :=
  ∃ y B C, r x y B ∧ s y z C ∧ A = B*C

namespace Rows

variable (L : Rows S U P r) (K : Rows S U P s)

omit [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem compatible (h : Sectors P) {i : L.labels} {j : K.labels}
    (hn : L.maps i * K.maps j ≠ 0) : L.b i = K.a j := by
  obtain ⟨_,_,ha⟩ := L.transfer (L.source i (left_ne_zero_of_mul hn))
  obtain ⟨_,_,hb⟩ := K.transfer (K.source j (right_ne_zero_of_mul hn))
  by_contra he
  apply hn
  calc
    _ = (L.maps i * Y (P (L.b i))) * (Y (P (K.a j)) * K.maps j) := by
      rw [last_anchor ha,hb.anchor]
    _ = 0 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (Y _),anchor_orth (h.orth _ _ he),
        Matrix.zero_mul,Matrix.mul_zero]

def product (H : Physical S) (h : Sectors P) : Rows S U P (splice r s) where
  labels := K.labels × L.labels
  space := K.space × L.space
  W := K.W.pair L.W
  E := prod K.E L.E
  code := K.code.pair L.code
  maps z := L.maps z.2 * K.maps z.1
  physical := compose H K.code L.code K.physical L.physical
  a z := L.a z.2
  b z := K.b z.1
  transfer := by
    rintro x z A ⟨y,B,C,hb,hc,rfl⟩
    obtain ⟨_,_,hv⟩ := L.transfer hb
    obtain ⟨_,_,hw⟩ := K.transfer hc
    exact ⟨_,_,hv.comp hw⟩
  source := by
    rintro ⟨j,i⟩ hn
    have hv := L.source i (left_ne_zero_of_mul hn)
    have hw := K.source j (right_ne_zero_of_mul hn)
    exact ⟨_,_,_,hv,(L.compatible K h hn).symm ▸ hw,rfl⟩
  onto := by
    rintro x z A ⟨y,B,C,hb,hc,rfl⟩
    obtain ⟨i,hi,_,rfl⟩ := L.onto hb
    obtain ⟨j,_,hj,rfl⟩ := K.onto hc
    exact ⟨(j,i),hi,hj,rfl⟩

omit [DecidableEq X] [DecidableEq D] [Nonempty D] in
include L in
theorem comparable {x y : J} {A B : Map X X} (ha : r x y A) (hb : r x y B) :
    Both S U U A B := by
  obtain ⟨i,_,_,he⟩ := L.onto ha
  obtain ⟨j,_,_,hf⟩ := L.onto hb
  exact ⟨L.space,L.labels,inferInstance,inferInstance,inferInstance,inferInstance,
    L.W,L.E,L.maps,L.code,L.physical,i,j,he,hf⟩

end Rows

end Route

end Holant.Pauli

