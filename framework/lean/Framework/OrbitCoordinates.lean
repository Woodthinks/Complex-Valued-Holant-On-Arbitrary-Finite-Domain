import Framework.CyclicCopy
import Framework.States

/-! Over a field a nonzero direction defines an affine coordinate along its prime-field line. A linear left inverse selects a transversal, and translation in these coordinates gives the connector exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic


variable (P : Type) [Field P] {K : Type} [Field K] [Algebra P K] (c : K)

theorem readout (k : c≠0) : ∃ f : K →ₗ[P] P, f c=1 := by
  have h : LinearMap.ker (LinearMap.toSpanSingleton P K c)=⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x t
    exact (smul_eq_zero.mp t).resolve_right k
  obtain ⟨f,e⟩ := LinearMap.exists_leftInverse_of_injective _ h
  exact ⟨f,by simpa using LinearMap.congr_fun e 1⟩

variable (f : K →ₗ[P] P) (h : f c=1)

def coordinates (h : f c=1) : (LinearMap.ker f) × P ≃ K where
  toFun x := x.1.val+x.2 • c
  invFun x := (⟨x-(f x) • c,by rw [LinearMap.mem_ker,map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self]⟩,f x)
  left_inv := by
    rintro ⟨⟨x,k⟩,y⟩
    rw [LinearMap.mem_ker] at k
    apply Prod.ext
    · apply Subtype.ext
      simp [map_smul,h,k]
    simp [map_smul,h,k]
  right_inv x := sub_add_cancel x _

theorem translated (y : P → (LinearMap.ker f) × P) :
    Connector y ↔ ∀ i, coordinates P c f h (y i)=coordinates P c f h (y 0)+i • c := by
  have k (i : P) : coordinates P c f h ((y 0).1,(y 0).2+i)=coordinates P c f h (y 0)+i • c := by
    simp only [coordinates,Equiv.coe_fn_mk,add_smul,add_assoc]
  constructor
  · exact fun a i => (congrArg _ (a i)).trans (k i)
  exact fun t i => (coordinates P c f h).injective ((t i).trans (k i).symm)

end Holant.Framework.Cyclic
