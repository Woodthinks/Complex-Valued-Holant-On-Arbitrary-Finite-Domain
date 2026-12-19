import Holant.ClassicalFiniteSpecial

/-!
# Finite menus of representatives

All exact solutions of a fixed finite multiplication and support table
are covered by finitely many open averaging neighborhoods. Union over
the finitely many tables of the prescribed sizes gives a menu independent
of the instance and of the weight labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

structure Menu where
  values : Set ℂ
  finite : values.Finite
  algebraic : ∀ z ∈ values, IsAlgebraic ℚ z

def Menu.combine {J : Type} [Finite J] (M : J → Menu) : Menu where
  values := ⋃ j, (M j).values
  finite := Set.finite_iUnion fun j => (M j).finite
  algebraic := by
    intro z h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact (M j).algebraic _ hj

theorem Menu.include {J : Type} [Finite J] (M : J → Menu) (j : J) :
    (M j).values ⊆ (Menu.combine M).values :=
  Set.subset_iUnion (fun j => (M j).values) j

variable {I X : Type} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]

theorem fixed_cover (p : I → Equiv.Perm I) (s : I → X → X → Bool) :
    ∃ M : Menu, ∀ A, Model p s A → ∃ B, Model p s B ∧
      (∀ i x y, B i x y ∈ M.values) ∧ IsUnit (avg A B) := by
  let J := {B : I → Op X // Model p s B ∧ ∀ i x y, IsAlgebraic ℚ (B i x y)}
  have h : {A | Model p s A} ⊆ ⋃ B : J, patch B.val := by
    intro A ha
    obtain ⟨B,g,alg,hb⟩ := Model.algebraic ha
    exact Set.mem_iUnion.mpr ⟨⟨B,g,alg⟩,hb⟩
  obtain ⟨t,g⟩ := (model_compact p s).elim_finite_subcover _ (fun B : J => patch_open B.val) h
  let f : ↥t × I × X × X → ℂ := fun x => x.1.val.val x.2.1 x.2.2.1 x.2.2.2
  have u : ∀ z ∈ Set.range f, IsAlgebraic ℚ z := by
    rintro _ ⟨x,rfl⟩
    exact x.1.val.property.2 _ _ _
  refine ⟨⟨_,Set.finite_range f,u⟩,fun A ha => ?_⟩
  obtain ⟨B,hb,hp⟩ := Set.mem_iUnion₂.mp (g ha)
  exact ⟨_,B.property.1,fun i x y => ⟨(⟨B,hb⟩,i,x,y),rfl⟩,hp⟩

theorem table_cover (I X : Type) [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I] :
    ∃ M : Menu, ∀ (p : I → Equiv.Perm I) (A : I → Op X) (L : Type) (ℓ : X → L),
      (∀ i, (A i)ᴴ * A i = 1) → (∀ i j, A i * A j = A (p i j)) →
      (∀ i x y z, A i x z ≠ 0 → A i y z ≠ 0 → ℓ x = ℓ y) →
      ∃ U : Rot X, Preserves ℓ U.val ∧ ∀ i x y, (U.val * A i * U.valᴴ) x y ∈ M.values := by
  choose M h using (fixed_cover (I := I) (X := X))
  refine ⟨Menu.combine (fun p => Menu.combine (M p)),fun p A L ℓ hu hm hl => ?_⟩
  let s := fun i x y => decide (A i x y ≠ 0)
  have ha : Model p s A := ⟨hu,hm,by simp [s]⟩
  obtain ⟨B,hb,hz,hw⟩ := h p s A ha
  have g : ∀ i x y z, s i x z = true → s i y z = true → ℓ x = ℓ y := by
    simpa only [s,decide_eq_true_eq] using hl
  obtain ⟨U,hU,e⟩ := ha.conjugate hb g hw
  refine ⟨U,hU,fun i x y => ?_⟩
  rw [e i]
  exact Menu.include _ p (Menu.include (M p) s (hz i x y))

end FiniteForm

end Holant.Pauli

