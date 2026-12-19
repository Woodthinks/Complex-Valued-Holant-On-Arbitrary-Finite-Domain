import Holant.ChannelFlagScanOrder
import Holant.ChannelFlagScanCenter

/-!
# Realizing every replay rule over a valuation ring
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


variable (v : Place K)

def Has {X : Type} (P : Placement C D X) (A : Op ℂ X) : Prop :=
  ∀ (f : Fintype X) (d : DecidableEq X), letI := f; letI := d; At v (induced W P) A

theorem has_iff {A : Op ℂ X} : Has W v P A ↔ At v (induced W P) A := by
  constructor
  · exact fun h => h inferInstance inferInstance
  intro h
  let F := ‹Fintype X›
  let E := ‹DecidableEq X›
  intro f d
  cases Subsingleton.elim f F
  cases Subsingleton.elim d E
  exact h

set_option maxHeartbeats 1600000 in
def system : Replay.System C D where
  Good := Good v
  Has := Has W v
  one := by
    intro X i P
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    exact (has_iff W P v).mpr (At.one _ _)
  pair := by
    intro X Y P Q A B h k
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    let _ : Fintype Y := Fintype.ofEquiv _ Q.basis
    rw [has_iff,induced_pair]
    exact At.pair ((has_iff W P v).mp h) ((has_iff W Q v).mp k)
  mul := by
    intro X i P A B h k
    rw [has_iff]
    exact At.mul ((has_iff W P v).mp h) ((has_iff W P v).mp k)
  move := by
    intro X Y P Q e B he h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    let _ : Fintype Y := Fintype.ofEquiv _ Q.basis
    rw [has_iff]
    exact At.order W he ((has_iff W Q v).mp h)
  transpose := by
    intro X P A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [has_iff,induced_dual]
    exact At.dual ((has_iff W P v).mp h)
  left := by
    intro X Y i P Q A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    have u := (has_iff W _ v).mp h
    rw [induced_pair] at u
    exact (has_iff W _ v).mpr u.trace
  sum := by
    intro X I i P A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    exact (has_iff W _ v).mpr (At.sum (s := univ) (fun j _ => (has_iff W P v).mp (h j)))
  support := by
    intro X i j P A B p r s h
    exact (has_iff W _ v).mpr (At.support p r s ((has_iff W P v).mp h))
  center := by
    intro X Y i j d z P Q M c h k
    have u := (has_iff W _ v).mp h
    rw [induced_pair] at u
    exact (has_iff W _ v).mpr (center M u c k)
  exchange := by
    intro X Y i j d z P Q M c h
    have u := (has_iff W _ v).mp h
    rw [induced_pair] at u
    rw [has_iff,induced_pair]
    exact exchange M u c


end ReplayOp
end Holant.Channel.Filtration