import Holant.ClassicalCatalog
import Holant.ClassicalPinnedResidue

/-! Physical labels, Pauli lines, and auxiliary path labels can use one
classical family. Enlarging the catalog preserves each displayed value
and every Gram comparison on its original sorts. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Display.Catalog
open ClassicalSum Cook.Directed
open scoped Classical
attribute [local instance] tupleSort

variable {C D σ τ I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} {M : τ → Type} [∀ s, Fintype (L s)] [∀ t, Fintype (M t)]

local instance sumFinite (z : σ ⊕ τ) : Fintype (Sum.elim L M z) := by
  cases z with
  | inl a => exact ‹∀ s, Fintype (L s)› a
  | inr b => exact ‹∀ t, Fintype (M t)› b

def combined (W : Catalog S L) (V : Catalog S M) : Catalog S (Sum.elim L M) where
  A := Sum.elim W.A V.A
  finite := fun
    | .inl a => W.finite a
    | .inr b => V.finite b
  decide := fun
    | .inl a => W.decide a
    | .inr b => V.decide b
  occupied := fun
    | .inl a => W.occupied a
    | .inr b => V.occupied b
  P := fun
    | .inl a => W.P a
    | .inr b => V.P b
  E := fun
    | .inl a => W.E a
    | .inr b => V.E b
  code := fun
    | .inl a => W.code a
    | .inr b => V.code b

variable [DecidableEq D] [Nonempty D] [Fintype I]
  (W : Catalog S L) (V : Catalog S M) (H : Physical S)

omit [Fintype I] in
theorem left_has {s : I → σ} {f : Tuple L s → ℂ} (h : W.Has s f) :
    ((W.combined V).family H).has (Sum.inl ∘ s) f := by
  exact (W.combined V).displayed H (s := Sum.inl ∘ s) (f := f)
    (by intro _ _; exact h)

omit [Fintype I] in
theorem right_has {s : I → τ} {f : Tuple M s → ℂ} (h : V.Has s f) :
    ((W.combined V).family H).has (Sum.inr ∘ s) f := by
  exact (W.combined V).displayed H (s := Sum.inr ∘ s) (f := f)
    (by intro _ _; exact h)

theorem left_envelope {s : I → σ} {f : Tuple L s → ℂ} (h : (W.family H).has s f) :
    ((W.combined V).family H).has (Sum.inl ∘ s) f := by
  change f ∈ Interpolation.cone {g : Tuple L s → ℂ | (W.combined V).Has (Sum.inl ∘ s) g}
  have hS : {g : Tuple L s → ℂ | W.Has s g} ⊆
      Interpolation.cone {g : Tuple L s → ℂ | (W.combined V).Has (Sum.inl ∘ s) g} := by
    intro g hg
    change W.Has s g at hg
    refine Interpolation.subset_cone _ ?_
    change W.Has s g
    exact @hg
  exact Interpolation.cone_mono hS h

theorem right_envelope {s : I → τ} {f : Tuple M s → ℂ} (h : (V.family H).has s f) :
    ((W.combined V).family H).has (Sum.inr ∘ s) f := by
  change f ∈ Interpolation.cone {g : Tuple M s → ℂ | (W.combined V).Has (Sum.inr ∘ s) g}
  have hS : {g : Tuple M s → ℂ | V.Has s g} ⊆
      Interpolation.cone {g : Tuple M s → ℂ | (W.combined V).Has (Sum.inr ∘ s) g} := by
    intro g hg
    change V.Has s g at hg
    refine Interpolation.subset_cone _ ?_
    change V.Has s g
    exact @hg
  exact Interpolation.cone_mono hS h

end Holant.Pauli.Display.Catalog
