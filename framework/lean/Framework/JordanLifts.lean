import Framework.LiftedBasis
import Framework.LongerChains

/-! Lifting a Jordan basis for the image. Its terminal vectors lie in the kernel, and an interior vector already has a prescribed preimage. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
noncomputable section
namespace Holant.Framework.Sliding
open Module
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (T : Module.End ℂ M)

def onImage : Module.End ℂ T.range := T.rangeRestrict.comp T.range.subtype

def Aligned {D : Type} (J : Chains D) (b : Basis D ℂ M) :=
  ∀ x, T (b x)=if J.a x<J.w x then b (J.up x) else 0

def Adapted := ∃ (D : Type) (J : Chains D) (b : Basis D ℂ M), Aligned T J b

variable {D : Type} (J : Chains D) (b : Basis D ℂ T.range)
variable (h : Aligned (onImage T) J b)
include h

theorem image_rule (x : D) :
    T (b x)=if J.a x<J.w x then (b (J.up x)).val else 0 := by
  change ((onImage T) (b x)).val=_
  rw [h x]
  split <;> rfl

theorem terminals :
    ∃ (U : Type) (c : Basis (Top J ⊕ U) ℂ T.ker),
      ∀ i : Top J, (c (Sum.inl i)).val=(b i.val).val := by
  have z (x : Top J) : (b x.val).val ∈ T.ker := by
    rw [LinearMap.mem_ker,image_rule T J b h,x.property,ite_eq_right (lt_irrefl _)]
  let v : Top J → T.ker := fun x => ⟨_,z x⟩
  have l : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp T.ker.subtype
    exact (b.linearIndependent.map' T.range.subtype
      (Submodule.ker_subtype _)).comp Subtype.val Subtype.val_injective
  obtain ⟨U,c,k⟩ := extend l
  exact ⟨U,c,fun i => congrArg Subtype.val (k i)⟩

theorem preimages :
    ∃ v : D → M, (∀ x, T (v x)=b x) ∧
      ∀ x, J.a x<J.w x → v (J.up x)=(b x).val := by
  have e (x : D) : ∃ y, T y=(b x).val := (b x).property
  choose y t using e
  refine ⟨fun x => if 0<J.a x then (b (J.down x)).val else y x,?_,?_⟩
  · intro x
    dsimp only
    split
    · rename_i n
      obtain ⟨a,p,q⟩ := J.before _ n
      have := J.bounded x
      rw [image_rule T J b h,ite_eq_left (by omega),q]
    exact t x
  intro x u
  obtain ⟨a,_,q⟩ := J.step _ u
  simp only [a,q,ite_eq_left (show 0<J.a x+1 from by omega)]

end Holant.Framework.Sliding
