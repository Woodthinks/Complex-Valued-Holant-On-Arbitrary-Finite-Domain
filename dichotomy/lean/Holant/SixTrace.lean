import Holant.SixRules
import Holant.ChannelChoiLoop

/-! Bending an available matrix opens its output and dual input as
two separate groups of coordinates. The first output can then be traced. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

namespace Rules
variable (R : Rules C D) {P : Placement C D X} {Q : Placement C D Y}

theorem swap_order (P : Placement C D X) (Q : Placement C D Y) :
    (P.pair Q).Order (Q.pair P) (Equiv.prodComm X Y) :=
  ⟨fun _ => Equiv.sumComm _ _,fun _ _ => rfl⟩

theorem same_order (P : Placement C D X) : P.Order P (Equiv.refl X) :=
  ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩

theorem assoc_order (P : Placement C D X) (Q : Placement C D Y) (U : Placement C D Z) :
    ((P.pair Q).pair U).Order (P.pair (Q.pair U)) (Equiv.prodAssoc X Y Z) :=
  ⟨fun _ => (Equiv.sumAssoc _ _ _).symm,fun _ _ => rfl⟩

theorem dual_pair (P : Placement C D X) (Q : Placement C D Y) :
    (P.pair Q).dual = P.dual.pair Q.dual := by
  unfold Placement.dual Placement.pair
  congr 1
  funext c p
  cases p <;> rfl

theorem positive_test (h : R.tests) (hp : R.powers)
    [Fintype X] [Fintype Y] {M : Op (X × Y)}
    (hm : M ∈ R.atPort (P.pair Q)) (hv : M.PosSemidef) : Channel.Passes M := by
  have hq := hp hv hm (1/2)
  rw [powerAt_root] at hq
  have ht := h hq
  rwa [(root_psd M).isHermitian.eq,root_sq hv] at ht

theorem unturn [Fintype X] {M : Op (X × X)} (hm : M ∈ R.atPort (P.pair P)) :
    unshuffle M ∈ R.atPort (P.pair P.dual) := by
  rw [undo_shuffle]
  exact R.reverse (R.mul hm (R.turn R.one))

theorem density [Fintype X] {M : Op X} (hm : M ∈ R.atPort P) :
    outer M ∈ R.atPort (P.pair P.dual) := by
  rw [← unshuffle_shuffle (outer M),shuffle_outer]
  exact R.unturn (R.pair hm (R.adj hm))

def firstOut (X Y : Type) : (X × Y × Y) × X ≃ (X × Y) × X × Y :=
  ⟨fun z => ((z.2,z.1.2.1),z.1.1,z.1.2.2),fun z => ((z.2.1,z.1.2,z.2.2),z.1.1),
    fun _ => rfl,fun _ => rfl⟩

theorem first_order (P : Placement C D X) (Q : Placement C D Y) :
    ((P.dual.pair (Q.pair Q.dual)).pair P).Order
      ((P.pair Q).pair (P.dual.pair Q.dual)) (firstOut X Y) := by
  let e (A B : Type) : ((A ⊕ B) ⊕ A ⊕ B) ≃ ((A ⊕ B ⊕ B) ⊕ A) :=
    { toFun
        | .inl (.inl x) => .inr x
        | .inl (.inr y) => .inl (.inr (.inl y))
        | .inr (.inl x) => .inl (.inl x)
        | .inr (.inr y) => .inl (.inr (.inr y))
      invFun
        | .inr x => .inl (.inl x)
        | .inl (.inr (.inl y)) => .inl (.inr y)
        | .inl (.inl x) => .inr (.inl x)
        | .inl (.inr (.inr y)) => .inr (.inr y)
      left_inv := by rintro ((x|y)|(x|y)) <;> rfl
      right_inv := by rintro ((x|(y|z))|a) <;> rfl }
  exact ⟨fun _ => e _ _,fun _ _ => rfl⟩

end Rules
end Holant.Six
