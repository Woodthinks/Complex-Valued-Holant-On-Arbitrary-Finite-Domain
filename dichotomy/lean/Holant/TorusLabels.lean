import Holant.TorusDiagonal

/-! Distinct weight evaluations receive separate labels. Repeated
coordinates are combined, and unused letters have zero price. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X D : Type} (V : Submodule ℝ (X → ℝ)) (a : X → D)

def Names : Prop := ∀ i j, a i = a j ↔ ∀ z ∈ V, z i = z j

def onLabels : Submodule ℝ (D → ℝ) where
  carrier := {u | (u ∘ a) ∈ V ∧ ∀ d, d ∉ Set.range a → u d = 0}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨V.add_mem ha hb,fun d hd => by rw [Pi.add_apply,ha' _ hd,hb' _ hd,add_zero]⟩
  smul_mem' := by
    rintro r _ ⟨ha,ha'⟩
    exact ⟨V.smul_mem r ha,fun d hd => by rw [Pi.smul_apply,ha' _ hd,smul_zero]⟩

variable {V a}
theorem Names.factor (h : Names V a) {z} (hz : z ∈ V) :
    ∃ u ∈ onLabels V a, ∀ i, z i = u (a i) := by
  let u d := if h : d ∈ Set.range a then z h.choose else 0
  have hu (i) : z i = u (a i) := by
    have e : a i ∈ Set.range a := ⟨i,rfl⟩
    rw [show u (a i) = z e.choose by simp only [u,dite_eq_left e]]
    exact (h _ _).mp e.choose_spec.symm z hz
  exact ⟨u,⟨by rw [← show z = u ∘ a from funext hu]; exact hz,
    fun d hd => by simp only [u,dite_eq_right hd]⟩,hu⟩

theorem labels_rational [Fintype D] (a : X → D)
    (h : ∀ x ∈ V, ∀ φ : ℝ →ₗ[ℚ] ℝ, (φ ∘ x) ∈ V) :
    extend (rational (onLabels V a)) = onLabels V a := by
  apply rational_span
  rintro u ⟨hu,hz⟩ φ
  exact ⟨h _ hu φ,fun d hd => by rw [Function.comp_apply,hz d hd,map_zero]⟩

theorem names_supported (V : Submodule ℝ (X → ℝ)) (f : X ↪ D) :
    ∃ a : X → D, Names V a := by
  let b (i : X) := fun z : V => z.val i
  let r (v : Set.range b) := v.property.choose
  let c (i) : Set.range b := ⟨b i,i,rfl⟩
  have he (i) : b (r (c i)) = b i := (c i).property.choose_spec
  refine ⟨fun i => f (r (c i)),fun i j => ?_⟩
  constructor
  · intro h z hz
    exact congrFun ((he i).symm.trans ((congrArg b (f.injective h)).trans (he j))) ⟨z,hz⟩
  intro h
  exact congrArg (fun v => f (r v)) (show c i = c j from
    Subtype.ext (funext fun z => h z.val z.property))

end Holant.Weight
