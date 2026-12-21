import Framework.JordanLifts

/-! The joint basis of preimages and kernel vectors carries the extended chains. This step also covers the zero vector space. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.Sliding
open Module
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (T : Module.End ℂ M)

theorem image_power (n : ℕ) (x : T.range) :
    (((onImage T)^n) x).val=(T^n) x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
    rfl

theorem image_vanish (n : ℕ) (h : T^(n+1)=0) : (onImage T)^n=0 := by
  apply LinearMap.ext
  rintro ⟨_,y,rfl⟩
  apply Subtype.ext
  rw [image_power]
  have u := LinearMap.congr_fun h y
  rw [pow_succ,Module.End.mul_apply] at u
  exact u

theorem grow_basis [FiniteDimensional ℂ M] (z : Adapted (onImage T)) : Adapted T := by
  obtain ⟨D,J,b,h⟩ := z
  obtain ⟨U,c,s⟩ := terminals T J b h
  obtain ⟨v,p,q⟩ := preimages T J b h
  let _ := FiniteDimensional.fintypeBasisIndex b
  let _ := FiniteDimensional.fintypeBasisIndex c
  obtain ⟨d,u,w⟩ := lift_basis T b c v p
  refine ⟨_,grow J U,d,?_⟩
  rintro (x|x)
  · have k := J.bounded x
    rw [u,p]
    change _=if J.a x<J.w x+1 then d (next J U x) else 0
    rw [ite_eq_left (by omega),next]
    split
    · rw [w,s]
    rw [u,q _ (by omega)]
  rw [w]
  have l : (grow J U).a (Sum.inr x)=(grow J U).w (Sum.inr x) := by cases x <;> rfl
  rw [l,ite_eq_right (lt_irrefl _)]
  exact (c x).property

end Holant.Framework.Sliding
