import Holant.WeightCompact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Matching prescribed positive moments on the surviving face. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

open Filter Topology

theorem variation (p q z u : X → ℝ) :
    HasDerivAt (fun t : ℝ => objective p q (z + t • u))
      (∑ i, (tilt p z i - q i) * u i) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h : HasDerivAt (fun t : ℝ => z i + t * u i) (u i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (u i)).const_add (z i)
  have g := (h.exp.const_mul (p i)).fun_sub (h.const_mul (q i))
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero,cost,tilt,
    sub_mul,mul_assoc] using g

variable {p q s : X → ℝ}

theorem fit (V : Submodule ℝ (X → ℝ))
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    ∃ z ∈ V, ∀ u ∈ V, ∑ i, (tilt p z i - q i) * u i = 0 := by
  obtain ⟨z,hz,hm⟩ := minimum hp hq V
  refine ⟨z,hz,fun u hu => ?_⟩
  have hc : IsLocalMin (fun t : ℝ => objective p q (z + t • u)) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [zero_smul,add_zero]
    exact hm _ (V.add_mem hz (V.smul_mem _ hu))
  exact hc.hasDerivAt_eq_zero (variation p q z u)

theorem face_fit (V : Submodule ℝ (X → ℝ)) (hp : ∀ x, 0 < p x)
    (hq : ∀ x, 0 ≤ q x) (he : ∀ x, s x = 0 ↔ 0 < q x) :
    ∃ z ∈ V, ∀ u ∈ V, ∑ i, (keep (tilt p z) s i - q i) * u i = 0 := by
  let Y := {x // s x = 0}
  let l : (X → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun v y => v y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := fit (V.map l) (p := l p) (q := l q)
    (fun y => hp y.val) (fun y => (he y.val).mp y.property)
  refine ⟨z,hz,fun u hu => ?_⟩
  let f := fun i => (keep (tilt p z) s i - q i) * u i
  have h0 (x : X) (hx : s x ≠ 0) : f x = 0 := by
    have e : q x = 0 := le_antisymm (le_of_not_gt (mt (he x).mpr hx)) (hq x)
    simp [f,keep,hx,e]
  have hu' : l u ∈ V.map l := ⟨u,hu,rfl⟩
  change ∑ i, f i = 0
  rw [← sum_subset (filter_subset (fun i => s i = 0) univ)
    (fun i _ hi => h0 i fun e => hi (mem_filter.mpr ⟨mem_univ i,e⟩))]
  rw [sum_subtype _ (fun x => mem_filter.trans (and_iff_right (mem_univ x))) f]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (h _ hu')
  unfold f keep
  simp only [i.property,ite_true]
  rfl

end Holant.Weight
