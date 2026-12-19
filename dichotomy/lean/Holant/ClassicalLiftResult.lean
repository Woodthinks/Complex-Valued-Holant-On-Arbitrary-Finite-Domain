import Holant.ClassicalLiftBridge

/-!
# Uniqueness of the normalized displayed transfer

The transfer is determined by its positive multiple. This makes the
choice of a pure matrix representative irrelevant to the displayed
map, including when the same branch is used repeatedly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Route

open Slot.Hilbert Transition

variable {X : Type} [Fintype X] [DecidableEq X]
  {P Q M : Op X} {T R : Op (X × X)} {A B : Map X X} {p : Prop}

structure Represents (L : Op (X × X)) (A : Map X X) : Prop where
  valid : Shape (choiGate A)
  positive : ∃ z : ℂ, 0 < z ∧ L = z • choiGate A

theorem Represents.zero : Represents (0 : Op (X × X)) 0 :=
  ⟨Shape.zero,1,one_pos,by rw [one_smul]; rfl⟩

theorem Represents.step (h : Step P Q M A p) (hp : P.PosSemidef)
    (he : ∃ z : ℂ, 0 < z ∧ T = z • choiGate A) : Represents T A :=
  ⟨choi_shape h hp,he⟩

theorem Represents.smul (u : Represents T A) {z : ℂ} (hz : 0 < z) : Represents (z • T) A := by
  obtain ⟨c,hc,he⟩ := u.positive
  exact ⟨u.valid,_,mul_pos hz hc,by rw [he,smul_smul]⟩

theorem Represents.scale_test {F G D : Op (X × X)} {A : Map (X × X) (X × X)}
    (u : Represents (test D F G) A) {z : ℂ} (hz : 0 < z) :
    Represents (test (z • D) F G) A := by
  rw [test_smul]
  exact u.smul (mul_pos hz hz)

theorem Represents.left_pos (u : Represents T A) : (left T).PosSemidef := by
  obtain ⟨c,hc,rfl⟩ := u.positive
  exact u.valid.positive hc

theorem Represents.value (u : Represents T A) :
    (powerAt u.left_pos (-1) ⊗ₖ (1 : Op X)) * T = choiGate A := by
  obtain ⟨c,hc,rfl⟩ := u.positive
  exact u.valid.remove hc

theorem Represents.unique (u : Represents T A) (v : Represents T B) : A = B := by
  have e : choiGate A = choiGate B := u.value.symm.trans v.value
  ext ⟨i,j⟩ ⟨x,y⟩
  exact congrArg (fun M : Op (X × X) => M (i,x) (j,y)) e

end Route

end Holant.Pauli

