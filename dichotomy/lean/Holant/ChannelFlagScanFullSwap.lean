import Holant.ChannelFlagScanAudience
import Holant.ClassicalSlotSwap

/-!
# Replaying the full exchange of two copies
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Cook.Directed Bundle Holant.Pauli Holant.Descent
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : C → View K D) (P : Placement C D X) (Q : Placement C D Y)


def swap (R : Type) [CommRing R] (X : Type) [DecidableEq X] : Op R (X × X) :=
  Matrix.of fun x y => if Equiv.prodComm X X x = y then 1 else 0

theorem swap_commutes (G : View K X) :
    swap K X * (G.pair G).g.val = (G.pair G).g.val * swap K X := by
  have l (x y : X × X) (M : Op K (X × X)) :
      (swap K X * M) x y = M (Equiv.prodComm X X x) y := by
    simp only [Matrix.mul_apply,swap,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single_of_mem (Equiv.prodComm X X x) (mem_univ _)]
    · simp
    exact fun j _ hj => ite_eq_right (Ne.symm hj)
  have r (x y : X × X) (M : Op K (X × X)) :
      (M * swap K X) x y = M x ((Equiv.prodComm X X).symm y) := by
    simp only [Matrix.mul_apply,swap,Matrix.of_apply,mul_ite,mul_one,mul_zero,← Equiv.eq_symm_apply]
    rw [Finset.sum_eq_single_of_mem ((Equiv.prodComm X X).symm y) (mem_univ _)]
    · simp
    exact fun j _ hj => ite_eq_right hj
  ext x y
  rw [l,r]
  exact mul_comm _ _

theorem full (G : View K X) (v : Place K) :
    At v (G.pair G) (Slot.flipGate (Equiv.prodComm X X)) := by
  have hu {R : Type} [CommRing R] (φ : v.A →+* R) :
      φ.mapMatrix (swap v.A X) = swap R X := by
    ext i j
    change φ (if Equiv.prodComm X X i = j then 1 else 0) =
      if Equiv.prodComm X X i = j then 1 else 0
    rw [apply_ite φ,map_one,map_zero]
  refine ⟨swap v.A X,hu _,?_⟩
  have hm := hu v.reduce
  rw [hm,stable,conj,← swap_commutes,Matrix.mul_assoc,(G.pair G).g.val_inv,Matrix.mul_one]
  intro x y h
  have e : Equiv.prodComm X X x = y := by
    by_contra n
    exact h (ite_eq_right n)
  subst y
  exact le_of_eq (add_comm _ _)

theorem fullSwap {Γ : Type} (v : Place K) (A : Γ → C → View K D) :
    (audience v A).double P (Slot.flipGate (Equiv.prodComm X X)) := by
  rintro _ ⟨t,rfl⟩
  rw [system_iff,induced_pair]
  exact full _ _


end ReplayOp
end Holant.Channel.Filtration