import Holant.ChannelFlagPortDual

/-! Identification of virtual axes at a selected end of each edge. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Pauli.Sites.Profile.PortFrame
open Change
variable {D : Type} {R S : PortFrame D}

structure Renaming (R S : PortFrame D) where
  block : R.J ≃ S.J
  axis : R.I ≃ S.I
  cell : ∀ j i,R.T j i ≃ S.T (block j) (axis i)
  words : ∀ j,Config (R.T j) ≃ Config (S.T (block j))
  labels : ∀ j i x,S.mark (block j) (axis i) (cell j i x) = R.mark j i x
  reads : ∀ j x i,words j x (axis i) = cell j i (x i)
  same : ∀ d j x,S.matrix d ⟨block j,words j x⟩ = R.matrix d ⟨j,x⟩
  on_block : ∀ j,HEq (block j) j
  on_axis : ∀ i,HEq (axis i) i
  on_cell : ∀ j i x,HEq (cell j i x) x

def identify (h : R = S) : Renaming R S := by
  subst S
  exact ⟨Equiv.refl _,Equiv.refl _,fun _ _ => Equiv.refl _,fun _ => Equiv.refl _,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => HEq.rfl,
    fun _ => HEq.rfl,fun _ _ _ => HEq.rfl⟩

def Renaming.index (e : Renaming R S) : (Σ j,Config (R.T j)) ≃ (Σ j,Config (S.T j)) :=
  Equiv.sigmaCongr e.block e.words

end Holant.Pauli.Sites.Profile.PortFrame
