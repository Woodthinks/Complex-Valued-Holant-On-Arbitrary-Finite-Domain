import Holant.WeightBalance

/-! Comparing the linear spaces of allowed filters at edges and vertices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}
namespace Pattern
variable (P : Pattern C D I A)
variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)]
  {K : Type} [Field K] (L : C → Submodule ℚ (D → ℚ))

variable (V : ∀ v, Submodule ℝ (A v → ℝ))

def localize (v : W) : ((Σ v,A v) → ℝ) →ₗ[ℝ] (A v → ℝ) where
  toFun z y := z ⟨v,y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def variations : Submodule ℝ ((Σ v,A v) → ℝ) where
  carrier := {z | ∀ v, localize v z ∈ V v}
  zero_mem' v := (V v).zero_mem
  add_mem' hx hy v := (V v).add_mem (hx v) (hy v)
  smul_mem' r _ hx v := (V v).smul_mem r (hx v)

structure Allows : Prop where
  constants : ∀ v (a : ℝ), (fun _ => a) ∈ V v
  labels : ∀ v i z, z ∈ extend (L (P.pin ⟨v,i⟩).1) → (z ∘ P.label v i) ∈ V v

variable {P L V}

omit [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)] in
theorem Allows.one (h : P.Allows L V) : (1 : (Σ v,A v) → ℝ) ∈ variations V :=
  fun v => h.constants v 1

omit [Fintype C] [Fintype D] [Fintype W] in
theorem Allows.delta (h : P.Allows L V) (z : C → D → ℝ) (hz : ∀ c, z c ∈ extend (L c)) :
    P.delta z ∈ variations V := by
  intro v
  let e := fun i : I v => P.pin ⟨v,i⟩
  let w := fun i : I v => z (e i).1 ∘ P.label v i
  have eq : localize v (P.delta z) = ∑ i, if (e i).2 then -w i else w i := by
    ext x
    simp only [Finset.sum_apply,localize,LinearMap.coe_mk,AddHom.coe_mk,Pattern.delta]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [e,w,Function.comp_apply]
    split <;> rfl
  rw [eq]
  apply Submodule.sum_mem
  intro j _
  have u : w j ∈ V v := h.labels _ _ _ (hz _)
  split
  · exact (V v).neg_mem u
  exact u

omit [Fintype C] [Fintype D] in
theorem Allows.incl (h : P.Allows L V) :
    extend (P.moves L) ≤ variations V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,z,_,hz,rfl⟩,rfl⟩
  have e : lift (offset a + P.change ℚ z) =
      lift (offset a) + P.change ℝ (fun c => lift (z c)) := by
    rw [← P.change_lift]
    ext i
    simp [lift]
  rw [e]
  exact (variations V).add_mem (fun v => h.constants v (a v)) (h.delta (fun c => lift (z c)) (fun c => lift_mem (hz c)))

end Pattern
end Holant.Weight
