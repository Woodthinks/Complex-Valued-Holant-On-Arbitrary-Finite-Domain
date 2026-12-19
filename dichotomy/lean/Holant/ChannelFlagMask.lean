import Holant.ChannelFlagLayer

/-!
# Support projections invariant under diagonal actions

If a subspace is invariant under a family of diagonal multipliers,
it is invariant under restriction to any union of character classes.
The proof annihilates one unwanted coordinate at a time. No division
by the order of a finite group occurs.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Extension


open Finset
open scoped Classical

variable {K T X : Type} [Field K]

def mask (p : X → Prop) (u : X → K) := fun i => if p i then u i else 0

variable (V : Submodule K (X → K)) (d : T → X → K)
  (stable : ∀ t (u : X → K), u ∈ V → (fun i => d t i * u i) ∈ V)
  {u : X → K}

include stable in
theorem isolate (h : u ∈ V) (i : X) (s : Finset X) :
    ∃ v ∈ V, ∀ j ∈ s, v j = if (fun t => d t j) = (fun t => d t i) then u j else 0 := by
  suffices ∃ v ∈ V, (∀ j, (fun t => d t j) = (fun t => d t i) → v j = u j) ∧
      ∀ j ∈ s, (fun t => d t j) ≠ (fun t => d t i) → v j = 0 by
    obtain ⟨v,hv,h₁,h₂⟩ := this
    exact ⟨v,hv,fun j hj => by split; exact h₁ _ ‹_›; exact h₂ _ hj ‹_›⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨u,h,fun _ _ => rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨v,hv,h₁,h₂⟩ := ih
    by_cases he : (fun t => d t a) = (fun t => d t i)
    · refine ⟨v,hv,h₁,fun j hj h => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · contradiction
      · exact h₂ _ hj h
    obtain ⟨t,ht⟩ := Function.ne_iff.mp he
    change d t a ≠ d t i at ht
    let z := (d t i - d t a)⁻¹ • ((fun j => d t j * v j) - d t a • v)
    have hz : z ∈ V :=
      V.smul_mem _ (V.sub_mem (stable t v hv) (V.smul_mem _ hv))
    refine ⟨z,hz,?_,?_⟩
    · intro j e
      have hj : d t j = d t i := congrFun e t
      change (d t i - d t a)⁻¹ * (d t j * v j - d t a * v j) = _
      rw [hj,← sub_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr ht.symm),h₁ j e]
    · intro j hj e
      change (d t i - d t a)⁻¹ * (d t j * v j - d t a * v j) = _
      rcases mem_insert.mp hj with rfl|hj
      · simp
      · rw [h₂ j hj e,mul_zero,mul_zero,sub_self,mul_zero]

variable [Fintype X]

include stable in
theorem mask_mem (p : X → Prop)
    (hp : ∀ i j, (∀ t, d t i = d t j) → p i → p j) (h : u ∈ V) : mask p u ∈ V := by
  let F := fun i t => d t i
  let S := (univ.filter p).image F
  let part := fun f : T → K => fun j => if F j = f then u j else 0
  have e : mask p u = ∑ f ∈ S, part f := by
    funext j
    have he : F j ∈ S ↔ p j := by
      constructor
      · intro hj
        obtain ⟨i,hi,he⟩ := mem_image.mp hj
        exact hp i j (congrFun he) (mem_filter.mp hi).2
      · intro hj
        exact mem_image_of_mem F (mem_filter.mpr ⟨mem_univ j,hj⟩)
    simp [mask,part,he]
  rw [e]
  refine V.sum_mem fun f hf => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  obtain ⟨v,hv,h₁⟩ := isolate V d stable h i univ
  have hv' : v = part (F i) := funext fun j => h₁ j (mem_univ _)
  exact hv' ▸ hv


end Extension

end Holant.Channel.Filtration