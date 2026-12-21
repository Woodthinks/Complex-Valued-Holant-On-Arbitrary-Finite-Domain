import Framework.Sample

/-! Finite linear readout from a family of tests. A functional is recoverable exactly when it vanishes on the common kernel. This is used for cuts even when the desired projection lies outside the ordinary span. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Separation
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type} [Fintype I]

theorem readout (a : I → Module.Dual ℂ V) (f : Module.Dual ℂ V) :
    (∃ c : I → ℂ, ∀ x, f x=∑ i, c i * a i x) ↔
      ∀ x, (∀ i, a i x=0) → f x=0 := by
  constructor
  · rintro ⟨c,h⟩ x t
    simp [h,t]
  intro h
  let L := LinearMap.pi a
  have k : LinearMap.ker L ≤ LinearMap.ker f := by
    intro x e
    exact h x (fun i => congrFun (LinearMap.mem_ker.mp e) i)
  let u := ((LinearMap.ker L).liftQ f k).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,s⟩ := LinearMap.exists_extend u
  have p (x : V) : g (L x)=f x := by
    change (g.comp L.range.subtype) (L.quotKerEquivRange ((LinearMap.ker L).mkQ x))=_
    rw [s]
    change ((LinearMap.ker L).liftQ f k) (L.quotKerEquivRange.symm
      (L.quotKerEquivRange ((LinearMap.ker L).mkQ x)))=_
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let b := Pi.basisFun ℂ I
  refine ⟨fun i => g (b i),fun x => ?_⟩
  rw [← p,← b.sum_repr (L x),map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl

end Holant.Framework.Separation
