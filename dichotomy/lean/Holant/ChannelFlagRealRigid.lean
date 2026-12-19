import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Detecting trivial real weights over the residue field

Integer relations on a finite array of real weights pass to a nonzero
array over any field as long as at least one weight was nonzero. This
uses a free integral basis of the group they generate. The particular
weights, and their sizes, never enter the prime bound.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Rigid

open Finset Module
open scoped Classical

variable {I K : Type} [Field K] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

abbrev Word (X : I → Type) := ∀ i, X i
abbrev Weights (R : Type) (X : I → Type) := ∀ i, X i → R

def Relations {R : Type} [AddCommGroup R] (S : Set (Word X)) (w : Weights R X) : Prop :=
  (∀ i, ∑ a, w i a = 0) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∑ i, w i (x i) = ∑ i, w i (y i)

theorem real_of_field {S : Set (Word X)}
    (h : ∀ z : Weights K X, Relations S z → ∀ i a, z i a = 0)
    {w : Weights ℝ X} (hw : Relations S w) : ∀ i a, w i a = 0 := by
  intro i a
  by_contra hn
  let q : (Σ i, X i) → ℝ := fun j => w j.1 j.2
  let M := Submodule.span ℤ (Set.range q)
  have hq (j) : q j ∈ M := Submodule.subset_span ⟨j,rfl⟩
  let x := fun j => (⟨q j,hq j⟩ : M)
  have hx : Submodule.span ℤ (Set.range x) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff M hq).mpr rfl
  let _ : Module.Free ℤ M := Module.free_of_finite_type_torsion_free hx
  let _ : Nontrivial M := ⟨x ⟨i,a⟩,0,fun e => hn (congrArg Subtype.val e)⟩
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨j⟩ := b.index_nonempty
  let L : M →ₗ[ℤ] K := b.constr ℤ (fun _ => 1)
  let z : Weights K X := fun i a => L (x ⟨i,a⟩)
  have hz : Relations S z := by
    constructor
    · intro i
      have h₁ : ∑ a, x ⟨i,a⟩ = 0 := by
        apply M.subtype_injective
        rw [map_sum,map_zero]
        exact hw.1 i
      exact (map_sum L _ _).symm.trans ((congrArg L h₁).trans (map_zero L))
    intro r hr t ht
    have h₂ : ∑ i, x ⟨i,r i⟩ = ∑ i, x ⟨i,t i⟩ := by
      apply M.subtype_injective
      rw [map_sum,map_sum]
      exact hw.2 r hr t ht
    exact (map_sum L _ _).symm.trans ((congrArg L h₂).trans (map_sum L _ _))
  have hL : L = 0 := LinearMap.ext_on_range hx fun t => h z hz t.1 t.2
  have e : L (b j) = 1 := b.constr_basis ℤ _ _
  simp [hL] at e


end Rigid
end Holant.Channel.Filtration