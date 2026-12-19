import Holant.ChannelFlagFactor

/-!
# Support projections in a filtration

If the zero part is split off and an operator is invertible on its
image, invariance under that operator implies invariance under the
support projection. This argument is valid over an arbitrary field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

section Linear

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def Invariant (U : Submodule K V) (A : V → V) := ∀ x ∈ U, A x ∈ U

theorem support {T : V →ₗ[K] V} {P : V → V} {U : Submodule K V}
    (h : Invariant U T) (h₂ : ∀ x, P (T x) = T x)
    (hi : ∀ x y, T x = T y → P x = P y) : Invariant U P := by
  let W := U ⊓ LinearMap.range T
  have hm : ∀ x ∈ W, T x ∈ W := fun x hx => ⟨h x hx.1,x,rfl⟩
  have hf (x) (hx : x ∈ W) : P x = x := by
    obtain ⟨z,hz⟩ := hx.2
    exact hz ▸ h₂ z
  have hj : Set.InjOn T W :=
    fun x hx y hy e => (hf x hx).symm.trans ((hi x y e).trans (hf y hy))
  have hs := (LinearMap.injOn_iff_surjOn hm).mp hj
  intro x hx
  obtain ⟨y,hy,he⟩ := hs (show T x ∈ W from ⟨h x hx,x,rfl⟩)
  rw [(hi y x he).symm,hf y hy]
  exact hy.1

theorem inverse {T : V →ₗ[K] V} {B P : V → V} {U : Submodule K V}
    (h : Invariant U T) (h₂ : ∀ x, P (T x) = T x)
    (hl : ∀ x, B (T x) = P x) (hr : ∀ x, T (B x) = P x) (hf : ∀ x, P (B x) = B x) :
    Invariant U P ∧ Invariant U B := by
  have hi (x y : V) (e : T x = T y) : P x = P y := by rw [← hl,← hl,e]
  have hp := support h h₂ hi
  let W := U ⊓ LinearMap.range T
  have hm : ∀ x ∈ W, T x ∈ W := fun x hx => ⟨h x hx.1,x,rfl⟩
  have he (x) (hx : x ∈ W) : P x = x := by
    obtain ⟨z,hz⟩ := hx.2
    exact hz ▸ h₂ z
  have hj : Set.InjOn T W :=
    fun x hx y hy e => (he x hx).symm.trans ((hi x y e).trans (he y hy))
  refine ⟨hp,fun x hx => ?_⟩
  obtain ⟨y,hy,ht⟩ := (LinearMap.injOn_iff_surjOn hm).mp hj
    (show P x ∈ W from ⟨hp _ hx,B x,hr x⟩)
  have hh := hi y (B x) (ht.trans (hr x).symm)
  rw [he y hy,hf] at hh
  exact hh ▸ hy.1

end Linear

end ReplayOp
end Holant.Channel.Filtration